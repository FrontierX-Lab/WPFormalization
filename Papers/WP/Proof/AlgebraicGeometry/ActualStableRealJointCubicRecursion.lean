import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicVector

/-! Recursion for the scaled discrepancy, rows 1 to 1498. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External.TopPairing (insertionCoeff)

variable (P : PsiTheory)

private theorem r1 : Row P [2, 2, 2, 2, 2] 1
    ⟨1, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 2, 2, 2] 0 (top0 P)
    (done_row P))
  have u := assemble (step_row P [2, 2, 2, 2, 2] 0) t
  exact u

private theorem r2 : Row P [2, 2, 2, 2] 2
    ⟨1, -1, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 2, 2] 1 (r1 P)
    (prepend_row (-1) [3, 2, 2, 2, 2] 0 (top1 P)
    (done_row P)))
  have u := assemble (step_row P [2, 2, 2, 2] 1) t
  exact u

private theorem r3 : Row P [2, 2, 2, 3] 1
    ⟨0, 1, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 2, 3] 0 (top1 P)
    (done_row P))
  have u := assemble (step_row P [2, 2, 2, 3] 0) t
  exact u

private theorem r4 : Row P [2, 2, 2] 3
    ⟨1, -3, 1,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 2] 2 (r2 P)
    (prepend_row (-2) [3, 2, 2, 2] 1 (r3 P)
    (prepend_row 1 [4, 2, 2, 2] 0 (top2 P)
    (done_row P))))
  have u := assemble (step_row P [2, 2, 2] 2) t
  exact u

private theorem r5 : Row P [2, 2, 3] 2
    ⟨0, 1, 0,
    -1, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 3] 1 (r3 P)
    (prepend_row (-1) [3, 2, 2, 3] 0 (top3 P)
    (done_row P)))
  have u := assemble (step_row P [2, 2, 3] 1) t
  exact u

private theorem r6 : Row P [2, 2, 4] 1
    ⟨0, 0, 1,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 4] 0 (top2 P)
    (done_row P))
  have u := assemble (step_row P [2, 2, 4] 0) t
  exact u

private theorem r7 : Row P [2, 2] 4
    ⟨1, -6, 4,
    3, -1, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2] 3 (r4 P)
    (prepend_row (-3) [3, 2, 2] 2 (r5 P)
    (prepend_row 3 [4, 2, 2] 1 (r6 P)
    (prepend_row (-1) [5, 2, 2] 0 (top4 P)
    (done_row P)))))
  have u := assemble (step_row P [2, 2] 3) t
  exact u

private theorem r8 : Row P [2, 3, 3] 1
    ⟨0, 0, 0,
    1, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 3, 3] 0 (top3 P)
    (done_row P))
  have u := assemble (step_row P [2, 3, 3] 0) t
  exact u

private theorem r9 : Row P [2, 3] 3
    ⟨0, 1, 0,
    -3, 0, 1,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 3] 2 (r5 P)
    (prepend_row (-2) [3, 2, 3] 1 (r8 P)
    (prepend_row 1 [4, 2, 3] 0 (top5 P)
    (done_row P))))
  have u := assemble (step_row P [2, 3] 2) t
  exact u

private theorem r10 : Row P [2, 4] 2
    ⟨0, 0, 1,
    0, 0, -1,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 4] 1 (r6 P)
    (prepend_row (-1) [3, 2, 4] 0 (top5 P)
    (done_row P)))
  have u := assemble (step_row P [2, 4] 1) t
  exact u

private theorem r11 : Row P [2, 5] 1
    ⟨0, 0, 0,
    0, 1, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 5] 0 (top4 P)
    (done_row P))
  have u := assemble (step_row P [2, 5] 0) t
  exact u

private theorem r12 : Row P [2] 5
    ⟨1, -10, 10,
    15, -5, -10,
    1, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 2] 4 (r7 P)
    (prepend_row (-4) [3, 2] 3 (r9 P)
    (prepend_row 6 [4, 2] 2 (r10 P)
    (prepend_row (-4) [5, 2] 1 (r11 P)
    (prepend_row 1 [6, 2] 0 (top6 P)
    (done_row P))))))
  have u := assemble (step_row P [2] 4) t
  exact u

private theorem r13 : Row P [3, 3] 2
    ⟨0, 0, 0,
    1, 0, 0,
    0, -1, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 3, 3] 1 (r8 P)
    (prepend_row (-1) [3, 3, 3] 0 (top7 P)
    (done_row P)))
  have u := assemble (step_row P [3, 3] 1) t
  exact u

private theorem r14 : Row P [3, 4] 1
    ⟨0, 0, 0,
    0, 0, 1,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 3, 4] 0 (top5 P)
    (done_row P))
  have u := assemble (step_row P [3, 4] 0) t
  exact u

private theorem r15 : Row P [3] 4
    ⟨0, 1, 0,
    -6, 0, 4,
    0, 3, -1,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 3] 3 (r9 P)
    (prepend_row (-3) [3, 3] 2 (r13 P)
    (prepend_row 3 [4, 3] 1 (r14 P)
    (prepend_row (-1) [5, 3] 0 (top8 P)
    (done_row P)))))
  have u := assemble (step_row P [3] 3) t
  exact u

private theorem r16 : Row P [4] 3
    ⟨0, 0, 1,
    0, 0, -3,
    0, 0, 0,
    1, 0⟩ := by
  have t := (prepend_row 1 [2, 4] 2 (r10 P)
    (prepend_row (-2) [3, 4] 1 (r14 P)
    (prepend_row 1 [4, 4] 0 (top9 P)
    (done_row P))))
  have u := assemble (step_row P [4] 2) t
  exact u

private theorem r17 : Row P [5] 2
    ⟨0, 0, 0,
    0, 1, 0,
    0, 0, -1,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 5] 1 (r11 P)
    (prepend_row (-1) [3, 5] 0 (top8 P)
    (done_row P)))
  have u := assemble (step_row P [5] 1) t
  exact u

private theorem r18 : Row P [6] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 6] 0 (top6 P)
    (done_row P))
  have u := assemble (step_row P [6] 0) t
  exact u

private theorem r19 : Row P [] 6
    ⟨1, -15, 20,
    45, -15, -60,
    6, -15, 15,
    10, -1⟩ := by
  have t := (prepend_row 1 [2] 5 (r12 P)
    (prepend_row (-5) [3] 4 (r15 P)
    (prepend_row 10 [4] 3 (r16 P)
    (prepend_row (-10) [5] 2 (r17 P)
    (prepend_row 5 [6] 1 (r18 P)
    (prepend_row (-1) [7] 0 (top10 P)
    (done_row P)))))))
  have u := assemble (step_row P [] 5) t
  exact u

private theorem r20 : Row P [1] 6
    ⟨10, -135, 160,
    360, -105, -420,
    36, -105, 90,
    60, -5⟩ := by
  have t := (prepend_row 4 [] 6 (r19 P)
    (prepend_row 6 [2] 5 (r12 P)
    (prepend_row (-15) [3] 4 (r15 P)
    (prepend_row 20 [4] 3 (r16 P)
    (prepend_row (-15) [5] 2 (r17 P)
    (prepend_row 6 [6] 1 (r18 P)
    (prepend_row (-1) [7] 0 (top10 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [] 6) t
  exact u

theorem r21 : Row P [0] 7
    ⟨49, -700, 875,
    1995, -609, -2485,
    224, -630, 574,
    385, -34⟩ := by
  have t := (prepend_row 7 [1] 6 (r20 P)
    (prepend_row (-21) [2] 5 (r12 P)
    (prepend_row 35 [3] 4 (r15 P)
    (prepend_row (-35) [4] 3 (r16 P)
    (prepend_row 21 [5] 2 (r17 P)
    (prepend_row (-7) [6] 1 (r18 P)
    (prepend_row 1 [7] 0 (top10 P)
    (done_row P))))))))
  have u := assemble (string_row P [] 7) t
  exact u

private theorem r22 : Row P [1, 2] 5
    ⟨10, -90, 80,
    120, -35, -70,
    6, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 5 [2] 5 (r12 P)
    (prepend_row 5 [2, 2] 4 (r7 P)
    (prepend_row (-10) [3, 2] 3 (r9 P)
    (prepend_row 10 [4, 2] 2 (r10 P)
    (prepend_row (-5) [5, 2] 1 (r11 P)
    (prepend_row 1 [6, 2] 0 (top6 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [2] 5) t
  exact u

private theorem r23 : Row P [0, 2] 6
    ⟨55, -565, 565,
    975, -294, -805,
    71, -105, 90,
    60, -5⟩ := by
  have t := (prepend_row 1 [1] 6 (r20 P)
    (prepend_row 6 [1, 2] 5 (r22 P)
    (prepend_row (-15) [2, 2] 4 (r7 P)
    (prepend_row 20 [3, 2] 3 (r9 P)
    (prepend_row (-15) [4, 2] 2 (r10 P)
    (prepend_row 6 [5, 2] 1 (r11 P)
    (prepend_row (-1) [6, 2] 0 (top6 P)
    (done_row P))))))))
  have u := assemble (string_row P [2] 6) t
  exact u

private theorem r24 : Row P [1, 3] 4
    ⟨0, 9, 0,
    -48, 0, 28,
    0, 21, -6,
    0, 0⟩ := by
  have t := (prepend_row 5 [3] 4 (r15 P)
    (prepend_row 4 [2, 3] 3 (r9 P)
    (prepend_row (-6) [3, 3] 2 (r13 P)
    (prepend_row 4 [4, 3] 1 (r14 P)
    (prepend_row (-1) [5, 3] 0 (top8 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [3] 4) t
  exact u

private theorem r25 : Row P [0, 3] 5
    ⟨1, 25, 10,
    -185, -5, 115,
    1, 95, -29,
    0, 0⟩ := by
  have t := (prepend_row 1 [2] 5 (r12 P)
    (prepend_row 5 [1, 3] 4 (r24 P)
    (prepend_row (-10) [2, 3] 3 (r9 P)
    (prepend_row 10 [3, 3] 2 (r13 P)
    (prepend_row (-5) [4, 3] 1 (r14 P)
    (prepend_row 1 [5, 3] 0 (top8 P)
    (done_row P)))))))
  have u := assemble (string_row P [3] 5) t
  exact u

private theorem r26 : Row P [1, 4] 3
    ⟨0, 0, 8,
    0, 0, -21,
    0, 0, 0,
    6, 0⟩ := by
  have t := (prepend_row 5 [4] 3 (r16 P)
    (prepend_row 3 [2, 4] 2 (r10 P)
    (prepend_row (-3) [3, 4] 1 (r14 P)
    (prepend_row 1 [4, 4] 0 (top9 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [4] 3) t
  exact u

private theorem r27 : Row P [0, 4] 4
    ⟨0, 1, 26,
    -6, 0, -70,
    0, 3, -1,
    23, 0⟩ := by
  have t := (prepend_row 1 [3] 4 (r15 P)
    (prepend_row 4 [1, 4] 3 (r26 P)
    (prepend_row (-6) [2, 4] 2 (r10 P)
    (prepend_row 4 [3, 4] 1 (r14 P)
    (prepend_row (-1) [4, 4] 0 (top9 P)
    (done_row P))))))
  have u := assemble (string_row P [4] 4) t
  exact u

private theorem r28 : Row P [1, 5] 2
    ⟨0, 0, 0,
    0, 7, 0,
    0, 0, -6,
    0, 0⟩ := by
  have t := (prepend_row 5 [5] 2 (r17 P)
    (prepend_row 2 [2, 5] 1 (r11 P)
    (prepend_row (-1) [3, 5] 0 (top8 P)
    (done_row P))))
  have u := assemble (dilaton_row P [5] 2) t
  exact u

private theorem r29 : Row P [0, 5] 3
    ⟨0, 0, 1,
    0, 18, -3,
    0, 0, -17,
    1, 0⟩ := by
  have t := (prepend_row 1 [4] 3 (r16 P)
    (prepend_row 3 [1, 5] 2 (r28 P)
    (prepend_row (-3) [2, 5] 1 (r11 P)
    (prepend_row 1 [3, 5] 0 (top8 P)
    (done_row P)))))
  have u := assemble (string_row P [5] 3) t
  exact u

private theorem r30 : Row P [1, 6] 1
    ⟨0, 0, 0,
    0, 0, 0,
    6, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 5 [6] 1 (r18 P)
    (prepend_row 1 [2, 6] 0 (top6 P)
    (done_row P)))
  have u := assemble (dilaton_row P [6] 1) t
  exact u

private theorem r31 : Row P [0, 6] 2
    ⟨0, 0, 0,
    0, 1, 0,
    11, 0, -1,
    0, 0⟩ := by
  have t := (prepend_row 1 [5] 2 (r17 P)
    (prepend_row 2 [1, 6] 1 (r30 P)
    (prepend_row (-1) [2, 6] 0 (top6 P)
    (done_row P))))
  have u := assemble (string_row P [6] 2) t
  exact u

private theorem r32 : Row P [1, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 5⟩ := by
  have t := (prepend_row 5 [7] 0 (top10 P)
    (done_row P))
  have u := assemble (dilaton_row P [7] 0) t
  exact u

private theorem r33 : Row P [0, 7] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 5⟩ := by
  have t := (prepend_row 1 [6] 1 (r18 P)
    (prepend_row 1 [1, 7] 0 (r32 P)
    (done_row P)))
  have u := assemble (string_row P [7] 1) t
  exact u

private theorem r34 : Row P [0, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [7] 0 (top10 P)
    (done_row P))
  have u := assemble (string_row P [8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r35 : Row P [0, 1] 7
    ⟨609, -7945, 8995,
    20475, -5607, -22820,
    1820, -5775, 4648,
    3115, -239⟩ := by
  have t := (prepend_row 5 [0] 7 (r21 P)
    (prepend_row 7 [2, 0] 6 (r23 P)
    (prepend_row (-21) [3, 0] 5 (r25 P)
    (prepend_row 35 [4, 0] 4 (r27 P)
    (prepend_row (-35) [5, 0] 3 (r29 P)
    (prepend_row 21 [6, 0] 2 (r31 P)
    (prepend_row (-7) [7, 0] 1 (r33 P)
    (prepend_row 1 [8, 0] 0 (r34 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r36 : Row P [0, 0] 8
    ⟨3388, -46410, 54936,
    126560, -35924, -148848,
    12328, -38150, 32186,
    21686, -1733⟩ := by
  have t := (prepend_row 8 [1, 0] 7 (r35 P)
    (prepend_row (-28) [2, 0] 6 (r23 P)
    (prepend_row 56 [3, 0] 5 (r25 P)
    (prepend_row (-70) [4, 0] 4 (r27 P)
    (prepend_row 56 [5, 0] 3 (r29 P)
    (prepend_row (-28) [6, 0] 2 (r31 P)
    (prepend_row 8 [7, 0] 1 (r33 P)
    (prepend_row (-1) [8, 0] 0 (r34 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0] 8) t
  exact u

private theorem r37 : Row P [1, 2, 2] 4
    ⟨10, -54, 32,
    24, -7, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 6 [2, 2] 4 (r7 P)
    (prepend_row 4 [2, 2, 2] 3 (r4 P)
    (prepend_row (-6) [3, 2, 2] 2 (r5 P)
    (prepend_row 4 [4, 2, 2] 1 (r6 P)
    (prepend_row (-1) [5, 2, 2] 0 (top4 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [2, 2] 4) t
  exact u

private theorem r38 : Row P [0, 2, 2] 5
    ⟨60, -410, 305,
    350, -104, -140,
    12, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2] 5 (r22 P)
    (prepend_row 1 [2, 1] 5 (r22 P)
    (prepend_row 5 [1, 2, 2] 4 (r37 P)
    (prepend_row (-10) [2, 2, 2] 3 (r4 P)
    (prepend_row 10 [3, 2, 2] 2 (r5 P)
    (prepend_row (-5) [4, 2, 2] 1 (r6 P)
    (prepend_row 1 [5, 2, 2] 0 (top4 P)
    (done_row P))))))))
  have u := assemble (string_row P [2, 2] 5) t
  exact u

private theorem r39 : Row P [1, 2, 3] 3
    ⟨0, 9, 0,
    -24, 0, 7,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 6 [2, 3] 3 (r9 P)
    (prepend_row 3 [2, 2, 3] 2 (r5 P)
    (prepend_row (-3) [3, 2, 3] 1 (r8 P)
    (prepend_row 1 [4, 2, 3] 0 (top5 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [2, 3] 3) t
  exact u

private theorem r40 : Row P [0, 2, 3] 4
    ⟨1, 33, 4,
    -131, -1, 55,
    0, 21, -6,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 3] 4 (r24 P)
    (prepend_row 1 [2, 2] 4 (r7 P)
    (prepend_row 4 [1, 2, 3] 3 (r39 P)
    (prepend_row (-6) [2, 2, 3] 2 (r5 P)
    (prepend_row 4 [3, 2, 3] 1 (r8 P)
    (prepend_row (-1) [4, 2, 3] 0 (top5 P)
    (done_row P)))))))
  have u := assemble (string_row P [2, 3] 4) t
  exact u

private theorem r41 : Row P [1, 2, 4] 2
    ⟨0, 0, 8,
    0, 0, -7,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 6 [2, 4] 2 (r10 P)
    (prepend_row 2 [2, 2, 4] 1 (r6 P)
    (prepend_row (-1) [3, 2, 4] 0 (top5 P)
    (done_row P))))
  have u := assemble (dilaton_row P [2, 4] 2) t
  exact u

private theorem r42 : Row P [0, 2, 4] 3
    ⟨0, 1, 29,
    -3, 0, -40,
    0, 0, 0,
    6, 0⟩ := by
  have t := (prepend_row 1 [1, 4] 3 (r26 P)
    (prepend_row 1 [2, 3] 3 (r9 P)
    (prepend_row 3 [1, 2, 4] 2 (r41 P)
    (prepend_row (-3) [2, 2, 4] 1 (r6 P)
    (prepend_row 1 [3, 2, 4] 0 (top5 P)
    (done_row P))))))
  have u := assemble (string_row P [2, 4] 3) t
  exact u

private theorem r43 : Row P [1, 2, 5] 1
    ⟨0, 0, 0,
    0, 7, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 6 [2, 5] 1 (r11 P)
    (prepend_row 1 [2, 2, 5] 0 (top4 P)
    (done_row P)))
  have u := assemble (dilaton_row P [2, 5] 1) t
  exact u

private theorem r44 : Row P [0, 2, 5] 2
    ⟨0, 0, 1,
    0, 20, -1,
    0, 0, -6,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 5] 2 (r28 P)
    (prepend_row 1 [2, 4] 2 (r10 P)
    (prepend_row 2 [1, 2, 5] 1 (r43 P)
    (prepend_row (-1) [2, 2, 5] 0 (top4 P)
    (done_row P)))))
  have u := assemble (string_row P [2, 5] 2) t
  exact u

private theorem r45 : Row P [1, 2, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    6, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 6 [2, 6] 0 (top6 P)
    (done_row P))
  have u := assemble (dilaton_row P [2, 6] 0) t
  exact u

private theorem r46 : Row P [0, 2, 6] 1
    ⟨0, 0, 0,
    0, 1, 0,
    12, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 6] 1 (r30 P)
    (prepend_row 1 [2, 5] 1 (r11 P)
    (prepend_row 1 [1, 2, 6] 0 (r45 P)
    (done_row P))))
  have u := assemble (string_row P [2, 6] 1) t
  exact u

private theorem r47 : Row P [0, 2, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 5⟩ := by
  have t := (prepend_row 1 [1, 7] 0 (r32 P)
    (prepend_row 1 [2, 6] 0 (top6 P)
    (done_row P)))
  have u := assemble (string_row P [2, 7] 0) t
  exact u

private theorem r48 : Row P [0, 1, 2] 6
    ⟨675, -6325, 5725,
    9855, -2667, -7280,
    569, -945, 720,
    480, -35⟩ := by
  have t := (prepend_row 6 [0, 2] 6 (r23 P)
    (prepend_row 6 [2, 0, 2] 5 (r38 P)
    (prepend_row (-15) [3, 0, 2] 4 (r40 P)
    (prepend_row 20 [4, 0, 2] 3 (r42 P)
    (prepend_row (-15) [5, 0, 2] 2 (r44 P)
    (prepend_row 6 [6, 0, 2] 1 (r46 P)
    (prepend_row (-1) [7, 0, 2] 0 (r47 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 2] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r49 : Row P [0, 0, 2] 7
    ⟨4109, -42490, 41811,
    77630, -21714, -67536,
    5468, -11655, 9352,
    6265, -479⟩ := by
  have t := (prepend_row 1 [0, 1] 7 (r35 P)
    (prepend_row 7 [1, 0, 2] 6 (r48 P)
    (prepend_row (-21) [2, 0, 2] 5 (r38 P)
    (prepend_row 35 [3, 0, 2] 4 (r40 P)
    (prepend_row (-35) [4, 0, 2] 3 (r42 P)
    (prepend_row 21 [5, 0, 2] 2 (r44 P)
    (prepend_row (-7) [6, 0, 2] 1 (r46 P)
    (prepend_row 1 [7, 0, 2] 0 (r47 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 2] 7) t
  exact u

private theorem r50 : Row P [1, 3, 3] 2
    ⟨0, 0, 0,
    8, 0, 0,
    0, -7, 0,
    0, 0⟩ := by
  have t := (prepend_row 6 [3, 3] 2 (r13 P)
    (prepend_row 2 [2, 3, 3] 1 (r8 P)
    (prepend_row (-1) [3, 3, 3] 0 (top7 P)
    (done_row P))))
  have u := assemble (dilaton_row P [3, 3] 2) t
  exact u

private theorem r51 : Row P [0, 3, 3] 3
    ⟨0, 2, 0,
    15, 0, 2,
    0, -20, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 3] 3 (r9 P)
    (prepend_row 1 [3, 2] 3 (r9 P)
    (prepend_row 3 [1, 3, 3] 2 (r50 P)
    (prepend_row (-3) [2, 3, 3] 1 (r8 P)
    (prepend_row 1 [3, 3, 3] 0 (top7 P)
    (done_row P))))))
  have u := assemble (string_row P [3, 3] 3) t
  exact u

private theorem r52 : Row P [1, 3, 4] 1
    ⟨0, 0, 0,
    0, 0, 7,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 6 [3, 4] 1 (r14 P)
    (prepend_row 1 [2, 3, 4] 0 (top5 P)
    (done_row P)))
  have u := assemble (dilaton_row P [3, 4] 1) t
  exact u

private theorem r53 : Row P [0, 3, 4] 2
    ⟨0, 0, 1,
    1, 0, 12,
    0, -1, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 4] 2 (r10 P)
    (prepend_row 1 [3, 3] 2 (r13 P)
    (prepend_row 2 [1, 3, 4] 1 (r52 P)
    (prepend_row (-1) [2, 3, 4] 0 (top5 P)
    (done_row P)))))
  have u := assemble (string_row P [3, 4] 2) t
  exact u

private theorem r54 : Row P [1, 3, 5] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 6,
    0, 0⟩ := by
  have t := (prepend_row 6 [3, 5] 0 (top8 P)
    (done_row P))
  have u := assemble (dilaton_row P [3, 5] 0) t
  exact u

private theorem r55 : Row P [0, 3, 5] 1
    ⟨0, 0, 0,
    0, 1, 1,
    0, 0, 6,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 5] 1 (r11 P)
    (prepend_row 1 [3, 4] 1 (r14 P)
    (prepend_row 1 [1, 3, 5] 0 (r54 P)
    (done_row P))))
  have u := assemble (string_row P [3, 5] 1) t
  exact u

private theorem r56 : Row P [0, 3, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 1,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 6] 0 (top6 P)
    (prepend_row 1 [3, 5] 0 (top8 P)
    (done_row P)))
  have u := assemble (string_row P [3, 6] 0) t
  exact u

private theorem r57 : Row P [0, 1, 3] 5
    ⟨11, 295, 90,
    -1905, -40, 1060,
    7, 865, -233,
    0, 0⟩ := by
  have t := (prepend_row 6 [0, 3] 5 (r25 P)
    (prepend_row 5 [2, 0, 3] 4 (r40 P)
    (prepend_row (-10) [3, 0, 3] 3 (r51 P)
    (prepend_row 10 [4, 0, 3] 2 (r53 P)
    (prepend_row (-5) [5, 0, 3] 1 (r55 P)
    (prepend_row 1 [6, 0, 3] 0 (r56 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 3] 5) t
  exact u

private theorem r58 : Row P [0, 0, 3] 6
    ⟨106, 750, 1030,
    -8205, -513, 4596,
    112, 4385, -1183,
    60, -5⟩ := by
  have t := (prepend_row 1 [0, 2] 6 (r23 P)
    (prepend_row 6 [1, 0, 3] 5 (r57 P)
    (prepend_row (-15) [2, 0, 3] 4 (r40 P)
    (prepend_row 20 [3, 0, 3] 3 (r51 P)
    (prepend_row (-15) [4, 0, 3] 2 (r53 P)
    (prepend_row 6 [5, 0, 3] 1 (r55 P)
    (prepend_row (-1) [6, 0, 3] 0 (r56 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 3] 6) t
  exact u

private theorem r59 : Row P [1, 4, 4] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    6, 0⟩ := by
  have t := (prepend_row 6 [4, 4] 0 (top9 P)
    (done_row P))
  have u := assemble (dilaton_row P [4, 4] 0) t
  exact u

private theorem r60 : Row P [0, 4, 4] 1
    ⟨0, 0, 0,
    0, 0, 2,
    0, 0, 0,
    6, 0⟩ := by
  have t := (prepend_row 1 [3, 4] 1 (r14 P)
    (prepend_row 1 [4, 3] 1 (r14 P)
    (prepend_row 1 [1, 4, 4] 0 (r59 P)
    (done_row P))))
  have u := assemble (string_row P [4, 4] 1) t
  exact u

private theorem r61 : Row P [0, 4, 5] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 1,
    1, 0⟩ := by
  have t := (prepend_row 1 [3, 5] 0 (top8 P)
    (prepend_row 1 [4, 4] 0 (top9 P)
    (done_row P)))
  have u := assemble (string_row P [4, 5] 0) t
  exact u

private theorem r62 : Row P [0, 1, 4] 4
    ⟨0, 10, 266,
    -54, 0, -644,
    0, 24, -7,
    185, 0⟩ := by
  have t := (prepend_row 6 [0, 4] 4 (r27 P)
    (prepend_row 4 [2, 0, 4] 3 (r42 P)
    (prepend_row (-6) [3, 0, 4] 2 (r53 P)
    (prepend_row 4 [4, 0, 4] 1 (r60 P)
    (prepend_row (-1) [5, 0, 4] 0 (r61 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 4] 4) t
  exact u

private theorem r63 : Row P [0, 0, 4] 5
    ⟨1, 65, 1060,
    -415, -5, -2595,
    1, 205, -63,
    836, 0⟩ := by
  have t := (prepend_row 1 [0, 3] 5 (r25 P)
    (prepend_row 5 [1, 0, 4] 4 (r62 P)
    (prepend_row (-10) [2, 0, 4] 3 (r42 P)
    (prepend_row 10 [3, 0, 4] 2 (r53 P)
    (prepend_row (-5) [4, 0, 4] 1 (r60 P)
    (prepend_row 1 [5, 0, 4] 0 (r61 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 4] 5) t
  exact u

private theorem r64 : Row P [0, 1, 5] 3
    ⟨0, 0, 9,
    0, 165, -24,
    0, 0, -137,
    7, 0⟩ := by
  have t := (prepend_row 6 [0, 5] 3 (r29 P)
    (prepend_row 3 [2, 0, 5] 2 (r44 P)
    (prepend_row (-3) [3, 0, 5] 1 (r55 P)
    (prepend_row 1 [4, 0, 5] 0 (r61 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 5] 3) t
  exact u

private theorem r65 : Row P [0, 0, 5] 4
    ⟨0, 1, 56,
    -6, 544, -156,
    0, 3, -490,
    50, 0⟩ := by
  have t := (prepend_row 1 [0, 4] 4 (r27 P)
    (prepend_row 4 [1, 0, 5] 3 (r64 P)
    (prepend_row (-6) [2, 0, 5] 2 (r44 P)
    (prepend_row 4 [3, 0, 5] 1 (r55 P)
    (prepend_row (-1) [4, 0, 5] 0 (r61 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 5] 4) t
  exact u

private theorem r66 : Row P [0, 1, 6] 2
    ⟨0, 0, 0,
    0, 8, 0,
    89, 0, -7,
    0, 0⟩ := by
  have t := (prepend_row 6 [0, 6] 2 (r31 P)
    (prepend_row 2 [2, 0, 6] 1 (r46 P)
    (prepend_row (-1) [3, 0, 6] 0 (r56 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 6] 2) t
  exact u

private theorem r67 : Row P [0, 0, 6] 3
    ⟨0, 0, 1,
    0, 39, -3,
    232, 0, -37,
    1, 0⟩ := by
  have t := (prepend_row 1 [0, 5] 3 (r29 P)
    (prepend_row 3 [1, 0, 6] 2 (r66 P)
    (prepend_row (-3) [2, 0, 6] 1 (r46 P)
    (prepend_row 1 [3, 0, 6] 0 (r56 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 6] 3) t
  exact u

private theorem r68 : Row P [0, 1, 7] 1
    ⟨0, 0, 0,
    0, 0, 0,
    7, 0, 0,
    0, 35⟩ := by
  have t := (prepend_row 6 [0, 7] 1 (r33 P)
    (prepend_row 1 [2, 0, 7] 0 (r47 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 7] 1) t
  exact u

private theorem r69 : Row P [0, 0, 7] 2
    ⟨0, 0, 0,
    0, 1, 0,
    24, 0, -1,
    0, 65⟩ := by
  have t := (prepend_row 1 [0, 6] 2 (r31 P)
    (prepend_row 2 [1, 0, 7] 1 (r68 P)
    (prepend_row (-1) [2, 0, 7] 0 (r47 P)
    (done_row P))))
  have u := assemble (string_row P [0, 7] 2) t
  exact u

private theorem r70 : Row P [0, 1, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 6⟩ := by
  have t := (prepend_row 6 [0, 8] 0 (r34 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 8] 0) t
  exact u

private theorem r71 : Row P [0, 0, 8] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 11⟩ := by
  have t := (prepend_row 1 [0, 7] 1 (r33 P)
    (prepend_row 1 [1, 0, 8] 0 (r70 P)
    (done_row P)))
  have u := assemble (string_row P [0, 8] 1) t
  exact u

private theorem r72 : Row P [0, 0, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [0, 8] 0 (r34 P)
    (done_row P))
  have u := assemble (string_row P [0, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r73 : Row P [0, 0, 1] 8
    ⟨50288, -635810, 690760,
    1587320, -411096, -1696632,
    126960, -433650, 329784,
    221928, -15823⟩ := by
  have t := (prepend_row 6 [0, 0] 8 (r36 P)
    (prepend_row 8 [2, 0, 0] 7 (r49 P)
    (prepend_row (-28) [3, 0, 0] 6 (r58 P)
    (prepend_row 56 [4, 0, 0] 5 (r63 P)
    (prepend_row (-70) [5, 0, 0] 4 (r65 P)
    (prepend_row 56 [6, 0, 0] 3 (r67 P)
    (prepend_row (-28) [7, 0, 0] 2 (r69 P)
    (prepend_row 8 [8, 0, 0] 1 (r71 P)
    (prepend_row (-1) [9, 0, 0] 0 (r72 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r74 : Row P [0, 0, 0] 9
    ⟨313446, -4137714, 4671576,
    10853514, -2895318, -12144762,
    936441, -3140382, 2481282,
    1677732, -123341⟩ := by
  have t := (prepend_row 9 [1, 0, 0] 8 (r73 P)
    (prepend_row (-36) [2, 0, 0] 7 (r49 P)
    (prepend_row 84 [3, 0, 0] 6 (r58 P)
    (prepend_row (-126) [4, 0, 0] 5 (r63 P)
    (prepend_row 126 [5, 0, 0] 4 (r65 P)
    (prepend_row (-84) [6, 0, 0] 3 (r67 P)
    (prepend_row 36 [7, 0, 0] 2 (r69 P)
    (prepend_row (-9) [8, 0, 0] 1 (r71 P)
    (prepend_row 1 [9, 0, 0] 0 (r72 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0] 9) t
  exact u

private theorem r75 : Row P [1, 2, 2, 2] 3
    ⟨10, -27, 8,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [2, 2, 2] 3 (r4 P)
    (prepend_row 3 [2, 2, 2, 2] 2 (r2 P)
    (prepend_row (-3) [3, 2, 2, 2] 1 (r3 P)
    (prepend_row 1 [4, 2, 2, 2] 0 (top2 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [2, 2, 2] 3) t
  exact u

private theorem r76 : Row P [0, 2, 2, 2] 4
    ⟨64, -260, 127,
    72, -21, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2] 4 (r37 P)
    (prepend_row 1 [2, 1, 2] 4 (r37 P)
    (prepend_row 1 [2, 2, 1] 4 (r37 P)
    (prepend_row 4 [1, 2, 2, 2] 3 (r75 P)
    (prepend_row (-6) [2, 2, 2, 2] 2 (r2 P)
    (prepend_row 4 [3, 2, 2, 2] 1 (r3 P)
    (prepend_row (-1) [4, 2, 2, 2] 0 (top2 P)
    (done_row P))))))))
  have u := assemble (string_row P [2, 2, 2] 4) t
  exact u

private theorem r77 : Row P [1, 2, 2, 3] 2
    ⟨0, 9, 0,
    -8, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [2, 2, 3] 2 (r5 P)
    (prepend_row 2 [2, 2, 2, 3] 1 (r3 P)
    (prepend_row (-1) [3, 2, 2, 3] 0 (top3 P)
    (done_row P))))
  have u := assemble (dilaton_row P [2, 2, 3] 2) t
  exact u

private theorem r78 : Row P [0, 2, 2, 3] 3
    ⟨1, 39, 1,
    -71, 0, 14,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 3] 3 (r39 P)
    (prepend_row 1 [2, 1, 3] 3 (r39 P)
    (prepend_row 1 [2, 2, 2] 3 (r4 P)
    (prepend_row 3 [1, 2, 2, 3] 2 (r77 P)
    (prepend_row (-3) [2, 2, 2, 3] 1 (r3 P)
    (prepend_row 1 [3, 2, 2, 3] 0 (top3 P)
    (done_row P)))))))
  have u := assemble (string_row P [2, 2, 3] 3) t
  exact u

private theorem r79 : Row P [1, 2, 2, 4] 1
    ⟨0, 0, 8,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [2, 2, 4] 1 (r6 P)
    (prepend_row 1 [2, 2, 2, 4] 0 (top2 P)
    (done_row P)))
  have u := assemble (dilaton_row P [2, 2, 4] 1) t
  exact u

private theorem r80 : Row P [0, 2, 2, 4] 2
    ⟨0, 1, 31,
    -1, 0, -14,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 4] 2 (r41 P)
    (prepend_row 1 [2, 1, 4] 2 (r41 P)
    (prepend_row 1 [2, 2, 3] 2 (r5 P)
    (prepend_row 2 [1, 2, 2, 4] 1 (r79 P)
    (prepend_row (-1) [2, 2, 2, 4] 0 (top2 P)
    (done_row P))))))
  have u := assemble (string_row P [2, 2, 4] 2) t
  exact u

private theorem r81 : Row P [1, 2, 2, 5] 0
    ⟨0, 0, 0,
    0, 7, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [2, 2, 5] 0 (top4 P)
    (done_row P))
  have u := assemble (dilaton_row P [2, 2, 5] 0) t
  exact u

private theorem r82 : Row P [0, 2, 2, 5] 1
    ⟨0, 0, 1,
    0, 21, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 5] 1 (r43 P)
    (prepend_row 1 [2, 1, 5] 1 (r43 P)
    (prepend_row 1 [2, 2, 4] 1 (r6 P)
    (prepend_row 1 [1, 2, 2, 5] 0 (r81 P)
    (done_row P)))))
  have u := assemble (string_row P [2, 2, 5] 1) t
  exact u

private theorem r83 : Row P [0, 2, 2, 6] 0
    ⟨0, 0, 0,
    0, 1, 0,
    12, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 6] 0 (r45 P)
    (prepend_row 1 [2, 1, 6] 0 (r45 P)
    (prepend_row 1 [2, 2, 5] 0 (top4 P)
    (done_row P))))
  have u := assemble (string_row P [2, 2, 6] 0) t
  exact u

private theorem r84 : Row P [0, 1, 2, 2] 5
    ⟨730, -4550, 3065,
    3510, -937, -1260,
    96, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [0, 2, 2] 5 (r38 P)
    (prepend_row 5 [2, 0, 2, 2] 4 (r76 P)
    (prepend_row (-10) [3, 0, 2, 2] 3 (r78 P)
    (prepend_row 10 [4, 0, 2, 2] 2 (r80 P)
    (prepend_row (-5) [5, 0, 2, 2] 1 (r82 P)
    (prepend_row 1 [6, 0, 2, 2] 0 (r83 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 2, 2] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r85 : Row P [0, 0, 2, 2] 6
    ⟨4790, -35285, 27496,
    38285, -10516, -21630,
    1702, -1890, 1440,
    960, -70⟩ := by
  have t := (prepend_row 1 [0, 1, 2] 6 (r48 P)
    (prepend_row 1 [0, 2, 1] 6 (r48 P)
    (prepend_row 6 [1, 0, 2, 2] 5 (r84 P)
    (prepend_row (-15) [2, 0, 2, 2] 4 (r76 P)
    (prepend_row 20 [3, 0, 2, 2] 3 (r78 P)
    (prepend_row (-15) [4, 0, 2, 2] 2 (r80 P)
    (prepend_row 6 [5, 0, 2, 2] 1 (r82 P)
    (prepend_row (-1) [6, 0, 2, 2] 0 (r83 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 2, 2] 6) t
  exact u

private theorem r86 : Row P [1, 2, 3, 3] 1
    ⟨0, 0, 0,
    8, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [2, 3, 3] 1 (r8 P)
    (prepend_row 1 [2, 2, 3, 3] 0 (top3 P)
    (done_row P)))
  have u := assemble (dilaton_row P [2, 3, 3] 1) t
  exact u

private theorem r87 : Row P [0, 2, 3, 3] 2
    ⟨0, 2, 0,
    21, 0, 0,
    0, -7, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 3, 3] 2 (r50 P)
    (prepend_row 1 [2, 2, 3] 2 (r5 P)
    (prepend_row 1 [2, 3, 2] 2 (r5 P)
    (prepend_row 2 [1, 2, 3, 3] 1 (r86 P)
    (prepend_row (-1) [2, 2, 3, 3] 0 (top3 P)
    (done_row P))))))
  have u := assemble (string_row P [2, 3, 3] 2) t
  exact u

private theorem r88 : Row P [1, 2, 3, 4] 0
    ⟨0, 0, 0,
    0, 0, 7,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [2, 3, 4] 0 (top5 P)
    (done_row P))
  have u := assemble (dilaton_row P [2, 3, 4] 0) t
  exact u

private theorem r89 : Row P [0, 2, 3, 4] 1
    ⟨0, 0, 1,
    1, 0, 14,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 3, 4] 1 (r52 P)
    (prepend_row 1 [2, 2, 4] 1 (r6 P)
    (prepend_row 1 [2, 3, 3] 1 (r8 P)
    (prepend_row 1 [1, 2, 3, 4] 0 (r88 P)
    (done_row P)))))
  have u := assemble (string_row P [2, 3, 4] 1) t
  exact u

private theorem r90 : Row P [0, 2, 3, 5] 0
    ⟨0, 0, 0,
    0, 1, 1,
    0, 0, 6,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 3, 5] 0 (r54 P)
    (prepend_row 1 [2, 2, 5] 0 (top4 P)
    (prepend_row 1 [2, 3, 4] 0 (top5 P)
    (done_row P))))
  have u := assemble (string_row P [2, 3, 5] 0) t
  exact u

private theorem r91 : Row P [0, 1, 2, 3] 4
    ⟨11, 375, 36,
    -1323, -8, 496,
    0, 189, -48,
    0, 0⟩ := by
  have t := (prepend_row 7 [0, 2, 3] 4 (r40 P)
    (prepend_row 4 [2, 0, 2, 3] 3 (r78 P)
    (prepend_row (-6) [3, 0, 2, 3] 2 (r87 P)
    (prepend_row 4 [4, 0, 2, 3] 1 (r89 P)
    (prepend_row (-1) [5, 0, 2, 3] 0 (r90 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 2, 3] 4) t
  exact u

private theorem r92 : Row P [0, 0, 2, 3] 5
    ⟨116, 1390, 560,
    -7255, -183, 3191,
    19, 1740, -467,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 3] 5 (r57 P)
    (prepend_row 1 [0, 2, 2] 5 (r38 P)
    (prepend_row 5 [1, 0, 2, 3] 4 (r91 P)
    (prepend_row (-10) [2, 0, 2, 3] 3 (r78 P)
    (prepend_row 10 [3, 0, 2, 3] 2 (r87 P)
    (prepend_row (-5) [4, 0, 2, 3] 1 (r89 P)
    (prepend_row 1 [5, 0, 2, 3] 0 (r90 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 2, 3] 5) t
  exact u

private theorem r93 : Row P [0, 2, 4, 4] 0
    ⟨0, 0, 0,
    0, 0, 2,
    0, 0, 0,
    6, 0⟩ := by
  have t := (prepend_row 1 [1, 4, 4] 0 (r59 P)
    (prepend_row 1 [2, 3, 4] 0 (top5 P)
    (prepend_row 1 [2, 4, 3] 0 (top5 P)
    (done_row P))))
  have u := assemble (string_row P [2, 4, 4] 0) t
  exact u

private theorem r94 : Row P [0, 1, 2, 4] 3
    ⟨0, 10, 293,
    -27, 0, -362,
    0, 0, 0,
    48, 0⟩ := by
  have t := (prepend_row 7 [0, 2, 4] 3 (r42 P)
    (prepend_row 3 [2, 0, 2, 4] 2 (r80 P)
    (prepend_row (-3) [3, 0, 2, 4] 1 (r89 P)
    (prepend_row 1 [4, 0, 2, 4] 0 (r93 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 2, 4] 3) t
  exact u

private theorem r95 : Row P [0, 0, 2, 4] 4
    ⟨1, 77, 1260,
    -283, -1, -1899,
    0, 45, -13,
    371, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 4] 4 (r62 P)
    (prepend_row 1 [0, 2, 3] 4 (r40 P)
    (prepend_row 4 [1, 0, 2, 4] 3 (r94 P)
    (prepend_row (-6) [2, 0, 2, 4] 2 (r80 P)
    (prepend_row 4 [3, 0, 2, 4] 1 (r89 P)
    (prepend_row (-1) [4, 0, 2, 4] 0 (r93 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 4] 4) t
  exact u

private theorem r96 : Row P [0, 1, 2, 5] 2
    ⟨0, 0, 9,
    0, 181, -8,
    0, 0, -48,
    0, 0⟩ := by
  have t := (prepend_row 7 [0, 2, 5] 2 (r44 P)
    (prepend_row 2 [2, 0, 2, 5] 1 (r82 P)
    (prepend_row (-1) [3, 0, 2, 5] 0 (r90 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 2, 5] 2) t
  exact u

private theorem r97 : Row P [0, 0, 2, 5] 3
    ⟨0, 1, 62,
    -3, 646, -87,
    0, 0, -275,
    13, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 5] 3 (r64 P)
    (prepend_row 1 [0, 2, 4] 3 (r42 P)
    (prepend_row 3 [1, 0, 2, 5] 2 (r96 P)
    (prepend_row (-3) [2, 0, 2, 5] 1 (r82 P)
    (prepend_row 1 [3, 0, 2, 5] 0 (r90 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 5] 3) t
  exact u

private theorem r98 : Row P [0, 1, 2, 6] 1
    ⟨0, 0, 0,
    0, 8, 0,
    96, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [0, 2, 6] 1 (r46 P)
    (prepend_row 1 [2, 0, 2, 6] 0 (r83 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 2, 6] 1) t
  exact u

private theorem r99 : Row P [0, 0, 2, 6] 2
    ⟨0, 0, 1,
    0, 43, -1,
    269, 0, -13,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 6] 2 (r66 P)
    (prepend_row 1 [0, 2, 5] 2 (r44 P)
    (prepend_row 2 [1, 0, 2, 6] 1 (r98 P)
    (prepend_row (-1) [2, 0, 2, 6] 0 (r83 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 2, 6] 2) t
  exact u

private theorem r100 : Row P [0, 1, 2, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    7, 0, 0,
    0, 35⟩ := by
  have t := (prepend_row 7 [0, 2, 7] 0 (r47 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 7] 0) t
  exact u

private theorem r101 : Row P [0, 0, 2, 7] 1
    ⟨0, 0, 0,
    0, 1, 0,
    26, 0, 0,
    0, 70⟩ := by
  have t := (prepend_row 1 [0, 1, 7] 1 (r68 P)
    (prepend_row 1 [0, 2, 6] 1 (r46 P)
    (prepend_row 1 [1, 0, 2, 7] 0 (r100 P)
    (done_row P))))
  have u := assemble (string_row P [0, 2, 7] 1) t
  exact u

private theorem r102 : Row P [0, 0, 2, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 11⟩ := by
  have t := (prepend_row 1 [0, 1, 8] 0 (r70 P)
    (prepend_row 1 [0, 2, 7] 0 (r47 P)
    (done_row P)))
  have u := assemble (string_row P [0, 2, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r103 : Row P [0, 0, 1, 2] 7
    ⟨59892, -570955, 515340,
    953960, -243516, -754614,
    55259, -129780, 94248,
    63105, -4322⟩ := by
  have t := (prepend_row 7 [0, 0, 2] 7 (r49 P)
    (prepend_row 7 [2, 0, 0, 2] 6 (r85 P)
    (prepend_row (-21) [3, 0, 0, 2] 5 (r92 P)
    (prepend_row 35 [4, 0, 0, 2] 4 (r95 P)
    (prepend_row (-35) [5, 0, 0, 2] 3 (r97 P)
    (prepend_row 21 [6, 0, 0, 2] 2 (r99 P)
    (prepend_row (-7) [7, 0, 0, 2] 1 (r101 P)
    (prepend_row 1 [8, 0, 0, 2] 0 (r102 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 2] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r104 : Row P [0, 0, 0, 2] 8
    ⟨401730, -4142964, 3990196,
    7760382, -2039974, -6821122,
    515115, -1324680, 1003170,
    674646, -47890⟩ := by
  have t := (prepend_row 1 [0, 0, 1] 8 (r73 P)
    (prepend_row 8 [1, 0, 0, 2] 7 (r103 P)
    (prepend_row (-28) [2, 0, 0, 2] 6 (r85 P)
    (prepend_row 56 [3, 0, 0, 2] 5 (r92 P)
    (prepend_row (-70) [4, 0, 0, 2] 4 (r95 P)
    (prepend_row 56 [5, 0, 0, 2] 3 (r97 P)
    (prepend_row (-28) [6, 0, 0, 2] 2 (r99 P)
    (prepend_row 8 [7, 0, 0, 2] 1 (r101 P)
    (prepend_row (-1) [8, 0, 0, 2] 0 (r102 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 2] 8) t
  exact u

private theorem r105 : Row P [1, 3, 3, 3] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 7, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [3, 3, 3] 0 (top7 P)
    (done_row P))
  have u := assemble (dilaton_row P [3, 3, 3] 0) t
  exact u

private theorem r106 : Row P [0, 3, 3, 3] 1
    ⟨0, 0, 0,
    3, 0, 0,
    0, 7, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 3, 3] 1 (r8 P)
    (prepend_row 1 [3, 2, 3] 1 (r8 P)
    (prepend_row 1 [3, 3, 2] 1 (r8 P)
    (prepend_row 1 [1, 3, 3, 3] 0 (r105 P)
    (done_row P)))))
  have u := assemble (string_row P [3, 3, 3] 1) t
  exact u

private theorem r107 : Row P [0, 3, 3, 4] 0
    ⟨0, 0, 0,
    0, 0, 2,
    0, 1, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [2, 3, 4] 0 (top5 P)
    (prepend_row 1 [3, 2, 4] 0 (top5 P)
    (prepend_row 1 [3, 3, 3] 0 (top7 P)
    (done_row P))))
  have u := assemble (string_row P [3, 3, 4] 0) t
  exact u

private theorem r108 : Row P [0, 1, 3, 3] 3
    ⟨0, 20, 0,
    159, 0, 16,
    0, -181, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [0, 3, 3] 3 (r51 P)
    (prepend_row 3 [2, 0, 3, 3] 2 (r87 P)
    (prepend_row (-3) [3, 0, 3, 3] 1 (r106 P)
    (prepend_row 1 [4, 0, 3, 3] 0 (r107 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 3, 3] 3) t
  exact u

private theorem r109 : Row P [0, 0, 3, 3] 4
    ⟨2, 134, 8,
    260, -2, 172,
    0, -613, -12,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 3] 4 (r40 P)
    (prepend_row 1 [0, 3, 2] 4 (r40 P)
    (prepend_row 4 [1, 0, 3, 3] 3 (r108 P)
    (prepend_row (-6) [2, 0, 3, 3] 2 (r87 P)
    (prepend_row 4 [3, 0, 3, 3] 1 (r106 P)
    (prepend_row (-1) [4, 0, 3, 3] 0 (r107 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 3, 3] 4) t
  exact u

private theorem r110 : Row P [0, 1, 3, 4] 2
    ⟨0, 0, 9,
    9, 0, 110,
    0, -8, 0,
    0, 0⟩ := by
  have t := (prepend_row 7 [0, 3, 4] 2 (r53 P)
    (prepend_row 2 [2, 0, 3, 4] 1 (r89 P)
    (prepend_row (-1) [3, 0, 3, 4] 0 (r107 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 3, 4] 2) t
  exact u

private theorem r111 : Row P [0, 0, 3, 4] 3
    ⟨0, 3, 53,
    36, 0, 252,
    0, -43, 0,
    6, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 4] 3 (r42 P)
    (prepend_row 1 [0, 3, 3] 3 (r51 P)
    (prepend_row 3 [1, 0, 3, 4] 2 (r110 P)
    (prepend_row (-3) [2, 0, 3, 4] 1 (r89 P)
    (prepend_row 1 [3, 0, 3, 4] 0 (r107 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 3, 4] 3) t
  exact u

private theorem r112 : Row P [0, 1, 3, 5] 1
    ⟨0, 0, 0,
    0, 8, 8,
    0, 0, 48,
    0, 0⟩ := by
  have t := (prepend_row 7 [0, 3, 5] 1 (r55 P)
    (prepend_row 1 [2, 0, 3, 5] 0 (r90 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 3, 5] 1) t
  exact u

private theorem r113 : Row P [0, 0, 3, 5] 2
    ⟨0, 0, 2,
    1, 35, 26,
    0, -1, 84,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 5] 2 (r44 P)
    (prepend_row 1 [0, 3, 4] 2 (r53 P)
    (prepend_row 2 [1, 0, 3, 5] 1 (r112 P)
    (prepend_row (-1) [2, 0, 3, 5] 0 (r90 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 3, 5] 2) t
  exact u

private theorem r114 : Row P [0, 1, 3, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    7, 0, 7,
    0, 0⟩ := by
  have t := (prepend_row 7 [0, 3, 6] 0 (r56 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 3, 6] 0) t
  exact u

private theorem r115 : Row P [0, 0, 3, 6] 1
    ⟨0, 0, 0,
    0, 2, 1,
    19, 0, 13,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 6] 1 (r46 P)
    (prepend_row 1 [0, 3, 5] 1 (r55 P)
    (prepend_row 1 [1, 0, 3, 6] 0 (r114 P)
    (done_row P))))
  have u := assemble (string_row P [0, 3, 6] 1) t
  exact u

private theorem r116 : Row P [0, 0, 3, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    2, 0, 1,
    0, 5⟩ := by
  have t := (prepend_row 1 [0, 2, 7] 0 (r47 P)
    (prepend_row 1 [0, 3, 6] 0 (r56 P)
    (done_row P)))
  have u := assemble (string_row P [0, 3, 7] 0) t
  exact u

private theorem r117 : Row P [0, 0, 1, 3] 6
    ⟨1408, 11640, 11480,
    -104160, -5172, 53394,
    1010, 49485, -12086,
    540, -40⟩ := by
  have t := (prepend_row 7 [0, 0, 3] 6 (r58 P)
    (prepend_row 6 [2, 0, 0, 3] 5 (r92 P)
    (prepend_row (-15) [3, 0, 0, 3] 4 (r109 P)
    (prepend_row 20 [4, 0, 0, 3] 3 (r111 P)
    (prepend_row (-15) [5, 0, 0, 3] 2 (r113 P)
    (prepend_row 6 [6, 0, 0, 3] 1 (r115 P)
    (prepend_row (-1) [7, 0, 0, 3] 0 (r116 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 3] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r118 : Row P [0, 0, 0, 3] 7
    ⟨11599, 14385, 108878,
    -491274, -53424, 236950,
    12008, 278229, -64189,
    9835, -754⟩ := by
  have t := (prepend_row 1 [0, 0, 2] 7 (r49 P)
    (prepend_row 7 [1, 0, 0, 3] 6 (r117 P)
    (prepend_row (-21) [2, 0, 0, 3] 5 (r92 P)
    (prepend_row 35 [3, 0, 0, 3] 4 (r109 P)
    (prepend_row (-35) [4, 0, 0, 3] 3 (r111 P)
    (prepend_row 21 [5, 0, 0, 3] 2 (r113 P)
    (prepend_row (-7) [6, 0, 0, 3] 1 (r115 P)
    (prepend_row 1 [7, 0, 0, 3] 0 (r116 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 3] 7) t
  exact u

private theorem r119 : Row P [0, 1, 4, 4] 1
    ⟨0, 0, 0,
    0, 0, 16,
    0, 0, 0,
    48, 0⟩ := by
  have t := (prepend_row 7 [0, 4, 4] 1 (r60 P)
    (prepend_row 1 [2, 0, 4, 4] 0 (r93 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 4, 4] 1) t
  exact u

private theorem r120 : Row P [0, 0, 4, 4] 2
    ⟨0, 0, 2,
    2, 0, 54,
    0, -2, 0,
    90, 0⟩ := by
  have t := (prepend_row 1 [0, 3, 4] 2 (r53 P)
    (prepend_row 1 [0, 4, 3] 2 (r53 P)
    (prepend_row 2 [1, 0, 4, 4] 1 (r119 P)
    (prepend_row (-1) [2, 0, 4, 4] 0 (r93 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 4, 4] 2) t
  exact u

private theorem r121 : Row P [0, 1, 4, 5] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 7,
    7, 0⟩ := by
  have t := (prepend_row 7 [0, 4, 5] 0 (r61 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 4, 5] 0) t
  exact u

private theorem r122 : Row P [0, 0, 4, 5] 1
    ⟨0, 0, 0,
    0, 1, 3,
    0, 0, 13,
    13, 0⟩ := by
  have t := (prepend_row 1 [0, 3, 5] 1 (r55 P)
    (prepend_row 1 [0, 4, 4] 1 (r60 P)
    (prepend_row 1 [1, 0, 4, 5] 0 (r121 P)
    (done_row P))))
  have u := assemble (string_row P [0, 4, 5] 1) t
  exact u

private theorem r123 : Row P [0, 0, 4, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 2,
    1, 0⟩ := by
  have t := (prepend_row 1 [0, 3, 6] 0 (r56 P)
    (prepend_row 1 [0, 4, 5] 0 (r61 P)
    (done_row P)))
  have u := assemble (string_row P [0, 4, 6] 0) t
  exact u

private theorem r124 : Row P [0, 0, 1, 4] 5
    ⟨12, 810, 13210,
    -4660, -45, -29655,
    8, 2070, -569,
    8483, 0⟩ := by
  have t := (prepend_row 7 [0, 0, 4] 5 (r63 P)
    (prepend_row 5 [2, 0, 0, 4] 4 (r95 P)
    (prepend_row (-10) [3, 0, 0, 4] 3 (r111 P)
    (prepend_row 10 [4, 0, 0, 4] 2 (r120 P)
    (prepend_row (-5) [5, 0, 0, 4] 1 (r122 P)
    (prepend_row 1 [6, 0, 0, 4] 0 (r123 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 4] 5) t
  exact u

private theorem r125 : Row P [0, 0, 0, 4] 6
    ⟨163, 4515, 62420,
    -31230, -762, -140601,
    159, 15300, -4326,
    44240, -5⟩ := by
  have t := (prepend_row 1 [0, 0, 3] 6 (r58 P)
    (prepend_row 6 [1, 0, 0, 4] 5 (r124 P)
    (prepend_row (-15) [2, 0, 0, 4] 4 (r95 P)
    (prepend_row 20 [3, 0, 0, 4] 3 (r111 P)
    (prepend_row (-15) [4, 0, 0, 4] 2 (r120 P)
    (prepend_row 6 [5, 0, 0, 4] 1 (r122 P)
    (prepend_row (-1) [6, 0, 0, 4] 0 (r123 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 4] 6) t
  exact u

private theorem r126 : Row P [0, 0, 5, 5] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 2,
    2, 0⟩ := by
  have t := (prepend_row 1 [0, 4, 5] 0 (r61 P)
    (prepend_row 1 [0, 5, 4] 0 (r61 P)
    (done_row P)))
  have u := assemble (string_row P [0, 5, 5] 0) t
  exact u

private theorem r127 : Row P [0, 0, 1, 5] 4
    ⟨0, 11, 628,
    -60, 6186, -1584,
    0, 27, -4984,
    452, 0⟩ := by
  have t := (prepend_row 7 [0, 0, 5] 4 (r65 P)
    (prepend_row 4 [2, 0, 0, 5] 3 (r97 P)
    (prepend_row (-6) [3, 0, 0, 5] 2 (r113 P)
    (prepend_row 4 [4, 0, 0, 5] 1 (r122 P)
    (prepend_row (-1) [5, 0, 0, 5] 0 (r126 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 5] 4) t
  exact u

private theorem r128 : Row P [0, 0, 0, 5] 5
    ⟨1, 110, 3600,
    -675, 24810, -9400,
    1, 330, -21456,
    2903, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 4] 5 (r63 P)
    (prepend_row 5 [1, 0, 0, 5] 4 (r127 P)
    (prepend_row (-10) [2, 0, 0, 5] 3 (r97 P)
    (prepend_row 10 [3, 0, 0, 5] 2 (r113 P)
    (prepend_row (-5) [4, 0, 0, 5] 1 (r122 P)
    (prepend_row 1 [5, 0, 0, 5] 0 (r126 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 5] 5) t
  exact u

private theorem r129 : Row P [0, 0, 1, 6] 3
    ⟨0, 0, 10,
    0, 396, -27,
    2375, 0, -335,
    8, 0⟩ := by
  have t := (prepend_row 7 [0, 0, 6] 3 (r67 P)
    (prepend_row 3 [2, 0, 0, 6] 2 (r99 P)
    (prepend_row (-3) [3, 0, 0, 6] 1 (r115 P)
    (prepend_row 1 [4, 0, 0, 6] 0 (r123 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 6] 3) t
  exact u

private theorem r130 : Row P [0, 0, 0, 6] 4
    ⟨0, 1, 90,
    -6, 1878, -254,
    7961, 3, -1702,
    81, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 5] 4 (r65 P)
    (prepend_row 4 [1, 0, 0, 6] 3 (r129 P)
    (prepend_row (-6) [2, 0, 0, 6] 2 (r99 P)
    (prepend_row 4 [3, 0, 0, 6] 1 (r115 P)
    (prepend_row (-1) [4, 0, 0, 6] 0 (r123 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 6] 4) t
  exact u

private theorem r131 : Row P [0, 0, 1, 7] 2
    ⟨0, 0, 0,
    0, 9, 0,
    218, 0, -8,
    0, 590⟩ := by
  have t := (prepend_row 7 [0, 0, 7] 2 (r69 P)
    (prepend_row 2 [2, 0, 0, 7] 1 (r101 P)
    (prepend_row (-1) [3, 0, 0, 7] 0 (r116 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 7] 2) t
  exact u

private theorem r132 : Row P [0, 0, 0, 7] 3
    ⟨0, 0, 1,
    0, 63, -3,
    810, 0, -60,
    1, 1565⟩ := by
  have t := (prepend_row 1 [0, 0, 6] 3 (r67 P)
    (prepend_row 3 [1, 0, 0, 7] 2 (r131 P)
    (prepend_row (-3) [2, 0, 0, 7] 1 (r101 P)
    (prepend_row 1 [3, 0, 0, 7] 0 (r116 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 7] 3) t
  exact u

private theorem r133 : Row P [0, 0, 1, 8] 1
    ⟨0, 0, 0,
    0, 0, 0,
    8, 0, 0,
    0, 88⟩ := by
  have t := (prepend_row 7 [0, 0, 8] 1 (r71 P)
    (prepend_row 1 [2, 0, 0, 8] 0 (r102 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 8] 1) t
  exact u

private theorem r134 : Row P [0, 0, 0, 8] 2
    ⟨0, 0, 0,
    0, 1, 0,
    39, 0, -1,
    0, 230⟩ := by
  have t := (prepend_row 1 [0, 0, 7] 2 (r69 P)
    (prepend_row 2 [1, 0, 0, 8] 1 (r133 P)
    (prepend_row (-1) [2, 0, 0, 8] 0 (r102 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 8] 2) t
  exact u

private theorem r135 : Row P [0, 0, 1, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 7⟩ := by
  have t := (prepend_row 7 [0, 0, 9] 0 (r72 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 9] 0) t
  exact u

private theorem r136 : Row P [0, 0, 0, 9] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 18⟩ := by
  have t := (prepend_row 1 [0, 0, 8] 1 (r71 P)
    (prepend_row 1 [1, 0, 0, 9] 0 (r135 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 9] 1) t
  exact u

private theorem r137 : Row P [0, 0, 0, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [0, 0, 9] 0 (r72 P)
    (done_row P))
  have u := assemble (string_row P [0, 0, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r138 : Row P [0, 0, 0, 1] 9
    ⟨5405694, -66403008, 69494124,
    160964874, -39662424, -165591468,
    11708505, -42677040, 30838932,
    20822382, -1391014⟩ := by
  have t := (prepend_row 7 [0, 0, 0] 9 (r74 P)
    (prepend_row 9 [2, 0, 0, 0] 8 (r104 P)
    (prepend_row (-36) [3, 0, 0, 0] 7 (r118 P)
    (prepend_row 84 [4, 0, 0, 0] 6 (r125 P)
    (prepend_row (-126) [5, 0, 0, 0] 5 (r128 P)
    (prepend_row 126 [6, 0, 0, 0] 4 (r130 P)
    (prepend_row (-84) [7, 0, 0, 0] 3 (r132 P)
    (prepend_row 36 [8, 0, 0, 0] 2 (r134 P)
    (prepend_row (-9) [9, 0, 0, 0] 1 (r136 P)
    (prepend_row 1 [10, 0, 0, 0] 0 (r137 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r139 : Row P [0, 0, 0, 0] 10
    ⟨37336992, -476791140, 516228000,
    1207868130, -305211015, -1293319800,
    93736342, -336902790, 251395803,
    170469216, -11666891⟩ := by
  have t := (prepend_row 10 [1, 0, 0, 0] 9 (r138 P)
    (prepend_row (-45) [2, 0, 0, 0] 8 (r104 P)
    (prepend_row 120 [3, 0, 0, 0] 7 (r118 P)
    (prepend_row (-210) [4, 0, 0, 0] 6 (r125 P)
    (prepend_row 252 [5, 0, 0, 0] 5 (r128 P)
    (prepend_row (-210) [6, 0, 0, 0] 4 (r130 P)
    (prepend_row 120 [7, 0, 0, 0] 3 (r132 P)
    (prepend_row (-45) [8, 0, 0, 0] 2 (r134 P)
    (prepend_row 10 [9, 0, 0, 0] 1 (r136 P)
    (prepend_row (-1) [10, 0, 0, 0] 0 (r137 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0] 10) t
  exact u

private theorem r140 : Row P [1, 2, 2, 2, 2] 2
    ⟨10, -9, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [2, 2, 2, 2] 2 (r2 P)
    (prepend_row 2 [2, 2, 2, 2, 2] 1 (r1 P)
    (prepend_row (-1) [3, 2, 2, 2, 2] 0 (top1 P)
    (done_row P))))
  have u := assemble (dilaton_row P [2, 2, 2, 2] 2) t
  exact u

private theorem r141 : Row P [0, 2, 2, 2, 2] 3
    ⟨67, -134, 32,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 2] 3 (r75 P)
    (prepend_row 1 [2, 1, 2, 2] 3 (r75 P)
    (prepend_row 1 [2, 2, 1, 2] 3 (r75 P)
    (prepend_row 1 [2, 2, 2, 1] 3 (r75 P)
    (prepend_row 3 [1, 2, 2, 2, 2] 2 (r140 P)
    (prepend_row (-3) [2, 2, 2, 2, 2] 1 (r1 P)
    (prepend_row 1 [3, 2, 2, 2, 2] 0 (top1 P)
    (done_row P))))))))
  have u := assemble (string_row P [2, 2, 2, 2] 3) t
  exact u

private theorem r142 : Row P [1, 2, 2, 2, 3] 1
    ⟨0, 9, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [2, 2, 2, 3] 1 (r3 P)
    (prepend_row 1 [2, 2, 2, 2, 3] 0 (top1 P)
    (done_row P)))
  have u := assemble (dilaton_row P [2, 2, 2, 3] 1) t
  exact u

private theorem r143 : Row P [0, 2, 2, 2, 3] 2
    ⟨1, 43, 0,
    -24, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 3] 2 (r77 P)
    (prepend_row 1 [2, 1, 2, 3] 2 (r77 P)
    (prepend_row 1 [2, 2, 1, 3] 2 (r77 P)
    (prepend_row 1 [2, 2, 2, 2] 2 (r2 P)
    (prepend_row 2 [1, 2, 2, 2, 3] 1 (r142 P)
    (prepend_row (-1) [2, 2, 2, 2, 3] 0 (top1 P)
    (done_row P)))))))
  have u := assemble (string_row P [2, 2, 2, 3] 2) t
  exact u

private theorem r144 : Row P [1, 2, 2, 2, 4] 0
    ⟨0, 0, 8,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [2, 2, 2, 4] 0 (top2 P)
    (done_row P))
  have u := assemble (dilaton_row P [2, 2, 2, 4] 0) t
  exact u

private theorem r145 : Row P [0, 2, 2, 2, 4] 1
    ⟨0, 1, 32,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 4] 1 (r79 P)
    (prepend_row 1 [2, 1, 2, 4] 1 (r79 P)
    (prepend_row 1 [2, 2, 1, 4] 1 (r79 P)
    (prepend_row 1 [2, 2, 2, 3] 1 (r3 P)
    (prepend_row 1 [1, 2, 2, 2, 4] 0 (r144 P)
    (done_row P))))))
  have u := assemble (string_row P [2, 2, 2, 4] 1) t
  exact u

private theorem r146 : Row P [0, 2, 2, 2, 5] 0
    ⟨0, 0, 1,
    0, 21, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 5] 0 (r81 P)
    (prepend_row 1 [2, 1, 2, 5] 0 (r81 P)
    (prepend_row 1 [2, 2, 1, 5] 0 (r81 P)
    (prepend_row 1 [2, 2, 2, 4] 0 (top2 P)
    (done_row P)))))
  have u := assemble (string_row P [2, 2, 2, 5] 0) t
  exact u

private theorem r147 : Row P [0, 1, 2, 2, 2] 4
    ⟨774, -2870, 1271,
    720, -189, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 2, 2] 4 (r76 P)
    (prepend_row 4 [2, 0, 2, 2, 2] 3 (r141 P)
    (prepend_row (-6) [3, 0, 2, 2, 2] 2 (r143 P)
    (prepend_row 4 [4, 0, 2, 2, 2] 1 (r145 P)
    (prepend_row (-1) [5, 0, 2, 2, 2] 0 (r146 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 2, 2, 2] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r148 : Row P [0, 0, 2, 2, 2] 5
    ⟨5400, -26235, 15071,
    13890, -3735, -3780,
    288, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2] 5 (r84 P)
    (prepend_row 1 [0, 2, 1, 2] 5 (r84 P)
    (prepend_row 1 [0, 2, 2, 1] 5 (r84 P)
    (prepend_row 5 [1, 0, 2, 2, 2] 4 (r147 P)
    (prepend_row (-10) [2, 0, 2, 2, 2] 3 (r141 P)
    (prepend_row 10 [3, 0, 2, 2, 2] 2 (r143 P)
    (prepend_row (-5) [4, 0, 2, 2, 2] 1 (r145 P)
    (prepend_row 1 [5, 0, 2, 2, 2] 0 (r146 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 2, 2, 2] 5) t
  exact u

private theorem r149 : Row P [1, 2, 2, 3, 3] 0
    ⟨0, 0, 0,
    8, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [2, 2, 3, 3] 0 (top3 P)
    (done_row P))
  have u := assemble (dilaton_row P [2, 2, 3, 3] 0) t
  exact u

private theorem r150 : Row P [0, 2, 2, 3, 3] 1
    ⟨0, 2, 0,
    24, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 3, 3] 1 (r86 P)
    (prepend_row 1 [2, 1, 3, 3] 1 (r86 P)
    (prepend_row 1 [2, 2, 2, 3] 1 (r3 P)
    (prepend_row 1 [2, 2, 3, 2] 1 (r3 P)
    (prepend_row 1 [1, 2, 2, 3, 3] 0 (r149 P)
    (done_row P))))))
  have u := assemble (string_row P [2, 2, 3, 3] 1) t
  exact u

private theorem r151 : Row P [0, 2, 2, 3, 4] 0
    ⟨0, 0, 1,
    1, 0, 14,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 3, 4] 0 (r88 P)
    (prepend_row 1 [2, 1, 3, 4] 0 (r88 P)
    (prepend_row 1 [2, 2, 2, 4] 0 (top2 P)
    (prepend_row 1 [2, 2, 3, 3] 0 (top3 P)
    (done_row P)))))
  have u := assemble (string_row P [2, 2, 3, 4] 0) t
  exact u

private theorem r152 : Row P [0, 1, 2, 2, 3] 3
    ⟨11, 435, 9,
    -711, 0, 126,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 2, 3] 3 (r78 P)
    (prepend_row 3 [2, 0, 2, 2, 3] 2 (r143 P)
    (prepend_row (-3) [3, 0, 2, 2, 3] 1 (r150 P)
    (prepend_row 1 [4, 0, 2, 2, 3] 0 (r151 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 2, 2, 3] 3) t
  exact u

private theorem r153 : Row P [0, 0, 2, 2, 3] 4
    ⟨124, 1980, 234,
    -5179, -37, 1482,
    0, 378, -96,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 3] 4 (r91 P)
    (prepend_row 1 [0, 2, 1, 3] 4 (r91 P)
    (prepend_row 1 [0, 2, 2, 2] 4 (r76 P)
    (prepend_row 4 [1, 0, 2, 2, 3] 3 (r152 P)
    (prepend_row (-6) [2, 0, 2, 2, 3] 2 (r143 P)
    (prepend_row 4 [3, 0, 2, 2, 3] 1 (r150 P)
    (prepend_row (-1) [4, 0, 2, 2, 3] 0 (r151 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 2, 2, 3] 4) t
  exact u

private theorem r154 : Row P [0, 1, 2, 2, 4] 2
    ⟨0, 10, 311,
    -9, 0, -126,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 2, 4] 2 (r80 P)
    (prepend_row 2 [2, 0, 2, 2, 4] 1 (r145 P)
    (prepend_row (-1) [3, 0, 2, 2, 4] 0 (r151 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 2, 2, 4] 2) t
  exact u

private theorem r155 : Row P [0, 0, 2, 2, 4] 3
    ⟨1, 86, 1425,
    -151, 0, -1074,
    0, 0, 0,
    96, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 4] 3 (r94 P)
    (prepend_row 1 [0, 2, 1, 4] 3 (r94 P)
    (prepend_row 1 [0, 2, 2, 3] 3 (r78 P)
    (prepend_row 3 [1, 0, 2, 2, 4] 2 (r154 P)
    (prepend_row (-3) [2, 0, 2, 2, 4] 1 (r145 P)
    (prepend_row 1 [3, 0, 2, 2, 4] 0 (r151 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 2, 4] 3) t
  exact u

private theorem r156 : Row P [0, 1, 2, 2, 5] 1
    ⟨0, 0, 9,
    0, 189, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 2, 5] 1 (r82 P)
    (prepend_row 1 [2, 0, 2, 2, 5] 0 (r146 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 2, 2, 5] 1) t
  exact u

private theorem r157 : Row P [0, 0, 2, 2, 5] 2
    ⟨0, 1, 66,
    -1, 719, -30,
    0, 0, -96,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 5] 2 (r96 P)
    (prepend_row 1 [0, 2, 1, 5] 2 (r96 P)
    (prepend_row 1 [0, 2, 2, 4] 2 (r80 P)
    (prepend_row 2 [1, 0, 2, 2, 5] 1 (r156 P)
    (prepend_row (-1) [2, 0, 2, 2, 5] 0 (r146 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 2, 5] 2) t
  exact u

private theorem r158 : Row P [0, 1, 2, 2, 6] 0
    ⟨0, 0, 0,
    0, 8, 0,
    96, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 2, 6] 0 (r83 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 2, 6] 0) t
  exact u

private theorem r159 : Row P [0, 0, 2, 2, 6] 1
    ⟨0, 0, 1,
    0, 45, 0,
    288, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 6] 1 (r98 P)
    (prepend_row 1 [0, 2, 1, 6] 1 (r98 P)
    (prepend_row 1 [0, 2, 2, 5] 1 (r82 P)
    (prepend_row 1 [1, 0, 2, 2, 6] 0 (r158 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 2, 2, 6] 1) t
  exact u

private theorem r160 : Row P [0, 0, 2, 2, 7] 0
    ⟨0, 0, 0,
    0, 1, 0,
    26, 0, 0,
    0, 70⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 7] 0 (r100 P)
    (prepend_row 1 [0, 2, 1, 7] 0 (r100 P)
    (prepend_row 1 [0, 2, 2, 6] 0 (r83 P)
    (done_row P))))
  have u := assemble (string_row P [0, 2, 2, 7] 0) t
  exact u

private theorem r161 : Row P [0, 0, 1, 2, 2] 6
    ⟨68880, -467685, 334400,
    464300, -116499, -238980,
    17046, -20790, 14400,
    9600, -630⟩ := by
  have t := (prepend_row 8 [0, 0, 2, 2] 6 (r85 P)
    (prepend_row 6 [2, 0, 0, 2, 2] 5 (r148 P)
    (prepend_row (-15) [3, 0, 0, 2, 2] 4 (r153 P)
    (prepend_row 20 [4, 0, 0, 2, 2] 3 (r155 P)
    (prepend_row (-15) [5, 0, 0, 2, 2] 2 (r157 P)
    (prepend_row 6 [6, 0, 0, 2, 2] 1 (r159 P)
    (prepend_row (-1) [7, 0, 0, 2, 2] 0 (r160 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 2, 2] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r162 : Row P [0, 0, 0, 2, 2] 7
    ⟨492849, -3798459, 3014683,
    4690329, -1210600, -3013878,
    221802, -391860, 283920,
    190050, -12984⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2] 7 (r103 P)
    (prepend_row 1 [0, 0, 2, 1] 7 (r103 P)
    (prepend_row 7 [1, 0, 0, 2, 2] 6 (r161 P)
    (prepend_row (-21) [2, 0, 0, 2, 2] 5 (r148 P)
    (prepend_row 35 [3, 0, 0, 2, 2] 4 (r153 P)
    (prepend_row (-35) [4, 0, 0, 2, 2] 3 (r155 P)
    (prepend_row 21 [5, 0, 0, 2, 2] 2 (r157 P)
    (prepend_row (-7) [6, 0, 0, 2, 2] 1 (r159 P)
    (prepend_row 1 [7, 0, 0, 2, 2] 0 (r160 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 2, 2] 7) t
  exact u

private theorem r163 : Row P [0, 2, 3, 3, 3] 0
    ⟨0, 0, 0,
    3, 0, 0,
    0, 7, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 3, 3, 3] 0 (r105 P)
    (prepend_row 1 [2, 2, 3, 3] 0 (top3 P)
    (prepend_row 1 [2, 3, 2, 3] 0 (top3 P)
    (prepend_row 1 [2, 3, 3, 2] 0 (top3 P)
    (done_row P)))))
  have u := assemble (string_row P [2, 3, 3, 3] 0) t
  exact u

private theorem r164 : Row P [0, 1, 2, 3, 3] 2
    ⟨0, 20, 0,
    213, 0, 0,
    0, -63, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 3, 3] 2 (r87 P)
    (prepend_row 2 [2, 0, 2, 3, 3] 1 (r150 P)
    (prepend_row (-1) [3, 0, 2, 3, 3] 0 (r163 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 2, 3, 3] 2) t
  exact u

private theorem r165 : Row P [0, 0, 2, 3, 3] 3
    ⟨2, 152, 2,
    587, 0, 44,
    0, -363, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 3, 3] 3 (r108 P)
    (prepend_row 1 [0, 2, 2, 3] 3 (r78 P)
    (prepend_row 1 [0, 2, 3, 2] 3 (r78 P)
    (prepend_row 3 [1, 0, 2, 3, 3] 2 (r164 P)
    (prepend_row (-3) [2, 0, 2, 3, 3] 1 (r150 P)
    (prepend_row 1 [3, 0, 2, 3, 3] 0 (r163 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 3, 3] 3) t
  exact u

private theorem r166 : Row P [0, 1, 2, 3, 4] 1
    ⟨0, 0, 9,
    9, 0, 126,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 3, 4] 1 (r89 P)
    (prepend_row 1 [2, 0, 2, 3, 4] 0 (r151 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 2, 3, 4] 1) t
  exact u

private theorem r167 : Row P [0, 0, 2, 3, 4] 2
    ⟨0, 3, 57,
    46, 0, 334,
    0, -15, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 3, 4] 2 (r110 P)
    (prepend_row 1 [0, 2, 2, 4] 2 (r80 P)
    (prepend_row 1 [0, 2, 3, 3] 2 (r87 P)
    (prepend_row 2 [1, 0, 2, 3, 4] 1 (r166 P)
    (prepend_row (-1) [2, 0, 2, 3, 4] 0 (r151 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 3, 4] 2) t
  exact u

private theorem r168 : Row P [0, 1, 2, 3, 5] 0
    ⟨0, 0, 0,
    0, 8, 8,
    0, 0, 48,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 3, 5] 0 (r90 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 3, 5] 0) t
  exact u

private theorem r169 : Row P [0, 0, 2, 3, 5] 1
    ⟨0, 0, 2,
    1, 37, 30,
    0, 0, 96,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 3, 5] 1 (r112 P)
    (prepend_row 1 [0, 2, 2, 5] 1 (r82 P)
    (prepend_row 1 [0, 2, 3, 4] 1 (r89 P)
    (prepend_row 1 [1, 0, 2, 3, 5] 0 (r168 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 2, 3, 5] 1) t
  exact u

private theorem r170 : Row P [0, 0, 2, 3, 6] 0
    ⟨0, 0, 0,
    0, 2, 1,
    19, 0, 13,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 3, 6] 0 (r114 P)
    (prepend_row 1 [0, 2, 2, 6] 0 (r83 P)
    (prepend_row 1 [0, 2, 3, 5] 0 (r90 P)
    (done_row P))))
  have u := assemble (string_row P [0, 2, 3, 6] 0) t
  exact u

private theorem r171 : Row P [0, 0, 1, 2, 3] 5
    ⟨1528, 19530, 6190,
    -89350, -1832, 35689,
    171, 19290, -4683,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 2, 3] 5 (r92 P)
    (prepend_row 5 [2, 0, 0, 2, 3] 4 (r153 P)
    (prepend_row (-10) [3, 0, 0, 2, 3] 3 (r165 P)
    (prepend_row 10 [4, 0, 0, 2, 3] 2 (r167 P)
    (prepend_row (-5) [5, 0, 0, 2, 3] 1 (r169 P)
    (prepend_row 1 [6, 0, 0, 2, 3] 0 (r170 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 2, 3] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r172 : Row P [0, 0, 0, 2, 3] 6
    ⟨13546, 66830, 71803,
    -513234, -25905, 219717,
    3719, 150630, -36741,
    1500, -110⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3] 6 (r117 P)
    (prepend_row 1 [0, 0, 2, 2] 6 (r85 P)
    (prepend_row 6 [1, 0, 0, 2, 3] 5 (r171 P)
    (prepend_row (-15) [2, 0, 0, 2, 3] 4 (r153 P)
    (prepend_row 20 [3, 0, 0, 2, 3] 3 (r165 P)
    (prepend_row (-15) [4, 0, 0, 2, 3] 2 (r167 P)
    (prepend_row 6 [5, 0, 0, 2, 3] 1 (r169 P)
    (prepend_row (-1) [6, 0, 0, 2, 3] 0 (r170 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 2, 3] 6) t
  exact u

private theorem r173 : Row P [0, 1, 2, 4, 4] 0
    ⟨0, 0, 0,
    0, 0, 16,
    0, 0, 0,
    48, 0⟩ := by
  have t := (prepend_row 8 [0, 2, 4, 4] 0 (r93 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 4, 4] 0) t
  exact u

private theorem r174 : Row P [0, 0, 2, 4, 4] 1
    ⟨0, 0, 2,
    2, 0, 60,
    0, 0, 0,
    96, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 4, 4] 1 (r119 P)
    (prepend_row 1 [0, 2, 3, 4] 1 (r89 P)
    (prepend_row 1 [0, 2, 4, 3] 1 (r89 P)
    (prepend_row 1 [1, 0, 2, 4, 4] 0 (r173 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 2, 4, 4] 1) t
  exact u

private theorem r175 : Row P [0, 0, 2, 4, 5] 0
    ⟨0, 0, 0,
    0, 1, 3,
    0, 0, 13,
    13, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 4, 5] 0 (r121 P)
    (prepend_row 1 [0, 2, 3, 5] 0 (r90 P)
    (prepend_row 1 [0, 2, 4, 4] 0 (r93 P)
    (done_row P))))
  have u := assemble (string_row P [0, 2, 4, 5] 0) t
  exact u

private theorem r176 : Row P [0, 0, 1, 2, 4] 4
    ⟨12, 942, 15446,
    -3136, -9, -21255,
    0, 450, -117,
    3723, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 2, 4] 4 (r95 P)
    (prepend_row 4 [2, 0, 0, 2, 4] 3 (r155 P)
    (prepend_row (-6) [3, 0, 0, 2, 4] 2 (r167 P)
    (prepend_row 4 [4, 0, 0, 2, 4] 1 (r174 P)
    (prepend_row (-1) [5, 0, 0, 2, 4] 0 (r175 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 2, 4] 4) t
  exact u

private theorem r177 : Row P [0, 0, 0, 2, 4] 5
    ⟨178, 6080, 77310,
    -25635, -272, -118956,
    27, 5910, -1608,
    25671, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 4] 5 (r124 P)
    (prepend_row 1 [0, 0, 2, 3] 5 (r92 P)
    (prepend_row 5 [1, 0, 0, 2, 4] 4 (r176 P)
    (prepend_row (-10) [2, 0, 0, 2, 4] 3 (r155 P)
    (prepend_row 10 [3, 0, 0, 2, 4] 2 (r167 P)
    (prepend_row (-5) [4, 0, 0, 2, 4] 1 (r174 P)
    (prepend_row 1 [5, 0, 0, 2, 4] 0 (r175 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 4] 5) t
  exact u

private theorem r178 : Row P [0, 0, 1, 2, 5] 3
    ⟨0, 11, 688,
    -30, 7215, -873,
    0, 0, -2763,
    117, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 2, 5] 3 (r97 P)
    (prepend_row 3 [2, 0, 0, 2, 5] 2 (r157 P)
    (prepend_row (-3) [3, 0, 0, 2, 5] 1 (r169 P)
    (prepend_row 1 [4, 0, 0, 2, 5] 0 (r175 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 2, 5] 3) t
  exact u

private theorem r179 : Row P [0, 0, 0, 2, 5] 4
    ⟨1, 126, 4252,
    -453, 30878, -6678,
    0, 72, -15102,
    1278, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 5] 4 (r127 P)
    (prepend_row 1 [0, 0, 2, 4] 4 (r95 P)
    (prepend_row 4 [1, 0, 0, 2, 5] 3 (r178 P)
    (prepend_row (-6) [2, 0, 0, 2, 5] 2 (r157 P)
    (prepend_row 4 [3, 0, 0, 2, 5] 1 (r169 P)
    (prepend_row (-1) [4, 0, 0, 2, 5] 0 (r175 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 5] 4) t
  exact u

private theorem r180 : Row P [0, 0, 1, 2, 6] 2
    ⟨0, 0, 10,
    0, 432, -9,
    2709, 0, -117,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 2, 6] 2 (r99 P)
    (prepend_row 2 [2, 0, 0, 2, 6] 1 (r159 P)
    (prepend_row (-1) [3, 0, 0, 2, 6] 0 (r170 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 2, 6] 2) t
  exact u

private theorem r181 : Row P [0, 0, 0, 2, 6] 3
    ⟨0, 1, 99,
    -3, 2205, -140,
    9657, 0, -948,
    21, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 6] 3 (r129 P)
    (prepend_row 1 [0, 0, 2, 5] 3 (r97 P)
    (prepend_row 3 [1, 0, 0, 2, 6] 2 (r180 P)
    (prepend_row (-3) [2, 0, 0, 2, 6] 1 (r159 P)
    (prepend_row 1 [3, 0, 0, 2, 6] 0 (r170 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 6] 3) t
  exact u

private theorem r182 : Row P [0, 0, 1, 2, 7] 1
    ⟨0, 0, 0,
    0, 9, 0,
    234, 0, 0,
    0, 630⟩ := by
  have t := (prepend_row 8 [0, 0, 2, 7] 1 (r101 P)
    (prepend_row 1 [2, 0, 0, 2, 7] 0 (r160 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 7] 1) t
  exact u

private theorem r183 : Row P [0, 0, 0, 2, 7] 2
    ⟨0, 0, 1,
    0, 69, -1,
    929, 0, -21,
    0, 1780⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 7] 2 (r131 P)
    (prepend_row 1 [0, 0, 2, 6] 2 (r99 P)
    (prepend_row 2 [1, 0, 0, 2, 7] 1 (r182 P)
    (prepend_row (-1) [2, 0, 0, 2, 7] 0 (r160 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 7] 2) t
  exact u

private theorem r184 : Row P [0, 0, 1, 2, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    8, 0, 0,
    0, 88⟩ := by
  have t := (prepend_row 8 [0, 0, 2, 8] 0 (r102 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 8] 0) t
  exact u

private theorem r185 : Row P [0, 0, 0, 2, 8] 1
    ⟨0, 0, 0,
    0, 1, 0,
    42, 0, 0,
    0, 246⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 8] 1 (r133 P)
    (prepend_row 1 [0, 0, 2, 7] 1 (r101 P)
    (prepend_row 1 [1, 0, 0, 2, 8] 0 (r184 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 2, 8] 1) t
  exact u

private theorem r186 : Row P [0, 0, 0, 2, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 18⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 9] 0 (r135 P)
    (prepend_row 1 [0, 0, 2, 8] 0 (r102 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 2, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r187 : Row P [0, 0, 0, 1, 2] 8
    ⟨6787242, -65070908, 58065784,
    112572222, -27334388, -91033964,
    6307831, -17624040, 12240060,
    8224860, -531802⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 2] 8 (r104 P)
    (prepend_row 8 [2, 0, 0, 0, 2] 7 (r162 P)
    (prepend_row (-28) [3, 0, 0, 0, 2] 6 (r172 P)
    (prepend_row 56 [4, 0, 0, 0, 2] 5 (r177 P)
    (prepend_row (-70) [5, 0, 0, 0, 2] 4 (r179 P)
    (prepend_row 56 [6, 0, 0, 0, 2] 3 (r181 P)
    (prepend_row (-28) [7, 0, 0, 0, 2] 2 (r183 P)
    (prepend_row 8 [8, 0, 0, 0, 2] 1 (r185 P)
    (prepend_row (-1) [9, 0, 0, 0, 2] 0 (r186 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r188 : Row P [0, 0, 0, 0, 2] 9
    ⟨49863870, -510433224, 480375456,
    965324556, -240524181, -843782556,
    60024985, -175269108, 126070740,
    85055040, -5657164⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1] 9 (r138 P)
    (prepend_row 9 [1, 0, 0, 0, 2] 8 (r187 P)
    (prepend_row (-36) [2, 0, 0, 0, 2] 7 (r162 P)
    (prepend_row 84 [3, 0, 0, 0, 2] 6 (r172 P)
    (prepend_row (-126) [4, 0, 0, 0, 2] 5 (r177 P)
    (prepend_row 126 [5, 0, 0, 0, 2] 4 (r179 P)
    (prepend_row (-84) [6, 0, 0, 0, 2] 3 (r181 P)
    (prepend_row 36 [7, 0, 0, 0, 2] 2 (r183 P)
    (prepend_row (-9) [8, 0, 0, 0, 2] 1 (r185 P)
    (prepend_row 1 [9, 0, 0, 0, 2] 0 (r186 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 2] 9) t
  exact u

private theorem r189 : Row P [0, 1, 3, 3, 3] 1
    ⟨0, 0, 0,
    27, 0, 0,
    0, 63, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 3, 3, 3] 1 (r106 P)
    (prepend_row 1 [2, 0, 3, 3, 3] 0 (r163 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 3, 3, 3] 1) t
  exact u

private theorem r190 : Row P [0, 0, 3, 3, 3] 2
    ⟨0, 6, 0,
    114, 0, 0,
    0, 98, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 3, 3] 2 (r87 P)
    (prepend_row 1 [0, 3, 2, 3] 2 (r87 P)
    (prepend_row 1 [0, 3, 3, 2] 2 (r87 P)
    (prepend_row 2 [1, 0, 3, 3, 3] 1 (r189 P)
    (prepend_row (-1) [2, 0, 3, 3, 3] 0 (r163 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 3, 3, 3] 2) t
  exact u

private theorem r191 : Row P [0, 1, 3, 3, 4] 0
    ⟨0, 0, 0,
    0, 0, 16,
    0, 8, 0,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 3, 3, 4] 0 (r107 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 3, 3, 4] 0) t
  exact u

private theorem r192 : Row P [0, 0, 3, 3, 4] 1
    ⟨0, 0, 2,
    5, 0, 44,
    0, 15, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 3, 4] 1 (r89 P)
    (prepend_row 1 [0, 3, 2, 4] 1 (r89 P)
    (prepend_row 1 [0, 3, 3, 3] 1 (r106 P)
    (prepend_row 1 [1, 0, 3, 3, 4] 0 (r191 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 3, 3, 4] 1) t
  exact u

private theorem r193 : Row P [0, 0, 3, 3, 5] 0
    ⟨0, 0, 0,
    0, 2, 4,
    0, 1, 12,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 3, 5] 0 (r90 P)
    (prepend_row 1 [0, 3, 2, 5] 0 (r90 P)
    (prepend_row 1 [0, 3, 3, 4] 0 (r107 P)
    (done_row P))))
  have u := assemble (string_row P [0, 3, 3, 5] 0) t
  exact u

private theorem r194 : Row P [0, 0, 1, 3, 3] 4
    ⟨24, 1644, 80,
    3764, -18, 1724,
    0, -6885, -108,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 3, 3] 4 (r109 P)
    (prepend_row 4 [2, 0, 0, 3, 3] 3 (r165 P)
    (prepend_row (-6) [3, 0, 0, 3, 3] 2 (r190 P)
    (prepend_row 4 [4, 0, 0, 3, 3] 1 (r192 P)
    (prepend_row (-1) [5, 0, 0, 3, 3] 0 (r193 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 3, 3] 4) t
  exact u

private theorem r195 : Row P [0, 0, 0, 3, 3] 5
    ⟨332, 9540, 1490,
    -445, -454, 14346,
    38, -26409, -1462,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 3] 5 (r92 P)
    (prepend_row 1 [0, 0, 3, 2] 5 (r92 P)
    (prepend_row 5 [1, 0, 0, 3, 3] 4 (r194 P)
    (prepend_row (-10) [2, 0, 0, 3, 3] 3 (r165 P)
    (prepend_row 10 [3, 0, 0, 3, 3] 2 (r190 P)
    (prepend_row (-5) [4, 0, 0, 3, 3] 1 (r192 P)
    (prepend_row 1 [5, 0, 0, 3, 3] 0 (r193 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 3, 3] 5) t
  exact u

private theorem r196 : Row P [0, 0, 3, 4, 4] 0
    ⟨0, 0, 0,
    0, 0, 6,
    0, 2, 0,
    6, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 4, 4] 0 (r93 P)
    (prepend_row 1 [0, 3, 3, 4] 0 (r107 P)
    (prepend_row 1 [0, 3, 4, 3] 0 (r107 P)
    (done_row P))))
  have u := assemble (string_row P [0, 3, 4, 4] 0) t
  exact u

private theorem r197 : Row P [0, 0, 1, 3, 4] 3
    ⟨0, 33, 589,
    411, 0, 2892,
    0, -432, 0,
    54, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 3, 4] 3 (r111 P)
    (prepend_row 3 [2, 0, 0, 3, 4] 2 (r167 P)
    (prepend_row (-3) [3, 0, 0, 3, 4] 1 (r192 P)
    (prepend_row 1 [4, 0, 0, 3, 4] 0 (r196 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 3, 4] 3) t
  exact u

private theorem r198 : Row P [0, 0, 0, 3, 4] 4
    ⟨3, 325, 3290,
    1365, -3, 8007,
    0, -2148, -25,
    581, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 4] 4 (r95 P)
    (prepend_row 1 [0, 0, 3, 3] 4 (r109 P)
    (prepend_row 4 [1, 0, 0, 3, 4] 3 (r197 P)
    (prepend_row (-6) [2, 0, 0, 3, 4] 2 (r167 P)
    (prepend_row 4 [3, 0, 0, 3, 4] 1 (r192 P)
    (prepend_row (-1) [4, 0, 0, 3, 4] 0 (r196 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 3, 4] 4) t
  exact u

private theorem r199 : Row P [0, 0, 1, 3, 5] 2
    ⟨0, 0, 20,
    10, 352, 264,
    0, -9, 852,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 3, 5] 2 (r113 P)
    (prepend_row 2 [2, 0, 0, 3, 5] 1 (r169 P)
    (prepend_row (-1) [3, 0, 0, 3, 5] 0 (r193 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 3, 5] 2) t
  exact u

private theorem r200 : Row P [0, 0, 0, 3, 5] 3
    ⟨0, 4, 169,
    60, 1593, 871,
    0, -69, 2005,
    19, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 5] 3 (r97 P)
    (prepend_row 1 [0, 0, 3, 4] 3 (r111 P)
    (prepend_row 3 [1, 0, 0, 3, 5] 2 (r199 P)
    (prepend_row (-3) [2, 0, 0, 3, 5] 1 (r169 P)
    (prepend_row 1 [3, 0, 0, 3, 5] 0 (r193 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 3, 5] 3) t
  exact u

private theorem r201 : Row P [0, 0, 1, 3, 6] 1
    ⟨0, 0, 0,
    0, 18, 9,
    171, 0, 117,
    0, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 3, 6] 1 (r115 P)
    (prepend_row 1 [2, 0, 0, 3, 6] 0 (r170 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 3, 6] 1) t
  exact u

private theorem r202 : Row P [0, 0, 0, 3, 6] 2
    ⟨0, 0, 3,
    1, 112, 42,
    592, -1, 292,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 6] 2 (r99 P)
    (prepend_row 1 [0, 0, 3, 5] 2 (r113 P)
    (prepend_row 2 [1, 0, 0, 3, 6] 1 (r201 P)
    (prepend_row (-1) [2, 0, 0, 3, 6] 0 (r170 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 3, 6] 2) t
  exact u

private theorem r203 : Row P [0, 0, 1, 3, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    16, 0, 8,
    0, 40⟩ := by
  have t := (prepend_row 8 [0, 0, 3, 7] 0 (r116 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 3, 7] 0) t
  exact u

private theorem r204 : Row P [0, 0, 0, 3, 7] 1
    ⟨0, 0, 0,
    0, 3, 1,
    61, 0, 21,
    0, 110⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 7] 1 (r101 P)
    (prepend_row 1 [0, 0, 3, 6] 1 (r115 P)
    (prepend_row 1 [1, 0, 0, 3, 7] 0 (r203 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 3, 7] 1) t
  exact u

private theorem r205 : Row P [0, 0, 0, 3, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    3, 0, 1,
    0, 16⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 8] 0 (r102 P)
    (prepend_row 1 [0, 0, 3, 7] 0 (r116 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 3, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r206 : Row P [0, 0, 0, 1, 3] 7
    ⟨180747, 393785, 1451653,
    -7467789, -652722, 3382988,
    133307, 3762045, -805061,
    108850, -7556⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 3] 7 (r118 P)
    (prepend_row 7 [2, 0, 0, 0, 3] 6 (r172 P)
    (prepend_row (-21) [3, 0, 0, 0, 3] 5 (r195 P)
    (prepend_row 35 [4, 0, 0, 0, 3] 4 (r198 P)
    (prepend_row (-35) [5, 0, 0, 0, 3] 3 (r200 P)
    (prepend_row 21 [6, 0, 0, 0, 3] 2 (r202 P)
    (prepend_row (-7) [7, 0, 0, 0, 3] 1 (r204 P)
    (prepend_row 1 [8, 0, 0, 0, 3] 0 (r205 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 3] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r207 : Row P [0, 0, 0, 0, 3] 8
    ⟨1486800, -2352210, 13455456,
    -37728516, -6475528, 14381200,
    1463476, 23221660, -4384421,
    1463840, -104394⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2] 8 (r104 P)
    (prepend_row 8 [1, 0, 0, 0, 3] 7 (r206 P)
    (prepend_row (-28) [2, 0, 0, 0, 3] 6 (r172 P)
    (prepend_row 56 [3, 0, 0, 0, 3] 5 (r195 P)
    (prepend_row (-70) [4, 0, 0, 0, 3] 4 (r198 P)
    (prepend_row 56 [5, 0, 0, 0, 3] 3 (r200 P)
    (prepend_row (-28) [6, 0, 0, 0, 3] 2 (r202 P)
    (prepend_row 8 [7, 0, 0, 0, 3] 1 (r204 P)
    (prepend_row (-1) [8, 0, 0, 0, 3] 0 (r205 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 3] 8) t
  exact u

private theorem r208 : Row P [0, 0, 1, 4, 4] 2
    ⟨0, 0, 20,
    20, 0, 546,
    0, -18, 0,
    906, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 4, 4] 2 (r120 P)
    (prepend_row 2 [2, 0, 0, 4, 4] 1 (r174 P)
    (prepend_row (-1) [3, 0, 0, 4, 4] 0 (r196 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 4, 4] 2) t
  exact u

private theorem r209 : Row P [0, 0, 0, 4, 4] 3
    ⟨0, 6, 160,
    126, 0, 1968,
    0, -138, 0,
    2448, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 3, 4] 3 (r111 P)
    (prepend_row 1 [0, 0, 4, 3] 3 (r111 P)
    (prepend_row 3 [1, 0, 0, 4, 4] 2 (r208 P)
    (prepend_row (-3) [2, 0, 0, 4, 4] 1 (r174 P)
    (prepend_row 1 [3, 0, 0, 4, 4] 0 (r196 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 4, 4] 3) t
  exact u

private theorem r210 : Row P [0, 0, 1, 4, 5] 1
    ⟨0, 0, 0,
    0, 9, 27,
    0, 0, 117,
    117, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 4, 5] 1 (r122 P)
    (prepend_row 1 [2, 0, 0, 4, 5] 0 (r175 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 4, 5] 1) t
  exact u

private theorem r211 : Row P [0, 0, 0, 4, 5] 2
    ⟨0, 0, 4,
    3, 52, 131,
    0, -3, 305,
    311, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 3, 5] 2 (r113 P)
    (prepend_row 1 [0, 0, 4, 4] 2 (r120 P)
    (prepend_row 2 [1, 0, 0, 4, 5] 1 (r210 P)
    (prepend_row (-1) [2, 0, 0, 4, 5] 0 (r175 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 4, 5] 2) t
  exact u

private theorem r212 : Row P [0, 0, 1, 4, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    8, 0, 16,
    8, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 4, 6] 0 (r123 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 4, 6] 0) t
  exact u

private theorem r213 : Row P [0, 0, 0, 4, 6] 1
    ⟨0, 0, 0,
    0, 3, 4,
    27, 0, 42,
    21, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 3, 6] 1 (r115 P)
    (prepend_row 1 [0, 0, 4, 5] 1 (r122 P)
    (prepend_row 1 [1, 0, 0, 4, 6] 0 (r212 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 4, 6] 1) t
  exact u

private theorem r214 : Row P [0, 0, 0, 4, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    3, 0, 3,
    1, 5⟩ := by
  have t := (prepend_row 1 [0, 0, 3, 7] 0 (r116 P)
    (prepend_row 1 [0, 0, 4, 6] 0 (r123 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 4, 7] 0) t
  exact u

private theorem r215 : Row P [0, 0, 0, 1, 4] 6
    ⟨2327, 67845, 917010,
    -421650, -8445, -1921230,
    1593, 187365, -48207,
    543651, -45⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 4] 6 (r125 P)
    (prepend_row 6 [2, 0, 0, 0, 4] 5 (r177 P)
    (prepend_row (-15) [3, 0, 0, 0, 4] 4 (r198 P)
    (prepend_row 20 [4, 0, 0, 0, 4] 3 (r209 P)
    (prepend_row (-15) [5, 0, 0, 0, 4] 2 (r211 P)
    (prepend_row 6 [6, 0, 0, 0, 4] 1 (r213 P)
    (prepend_row (-1) [7, 0, 0, 0, 4] 0 (r214 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 4] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r216 : Row P [0, 0, 0, 0, 4] 7
    ⟨24255, 372785, 5014072,
    -2861061, -105861, -10499496,
    22406, 1395261, -362631,
    3217341, -1064⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 3] 7 (r118 P)
    (prepend_row 7 [1, 0, 0, 0, 4] 6 (r215 P)
    (prepend_row (-21) [2, 0, 0, 0, 4] 5 (r177 P)
    (prepend_row 35 [3, 0, 0, 0, 4] 4 (r198 P)
    (prepend_row (-35) [4, 0, 0, 0, 4] 3 (r209 P)
    (prepend_row 21 [5, 0, 0, 0, 4] 2 (r211 P)
    (prepend_row (-7) [6, 0, 0, 0, 4] 1 (r213 P)
    (prepend_row 1 [7, 0, 0, 0, 4] 0 (r214 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 4] 7) t
  exact u

private theorem r217 : Row P [0, 0, 1, 5, 5] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 16,
    16, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 5, 5] 0 (r126 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 5, 5] 0) t
  exact u

private theorem r218 : Row P [0, 0, 0, 5, 5] 1
    ⟨0, 0, 0,
    0, 2, 6,
    0, 0, 42,
    42, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 4, 5] 1 (r122 P)
    (prepend_row 1 [0, 0, 5, 4] 1 (r122 P)
    (prepend_row 1 [1, 0, 0, 5, 5] 0 (r217 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 5, 5] 1) t
  exact u

private theorem r219 : Row P [0, 0, 0, 5, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 4,
    3, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 4, 6] 0 (r123 P)
    (prepend_row 1 [0, 0, 5, 5] 0 (r126 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 5, 6] 0) t
  exact u

private theorem r220 : Row P [0, 0, 0, 1, 5] 5
    ⟨13, 1470, 48410,
    -8235, 337450, -116020,
    9, 3660, -264364,
    32327, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 5] 5 (r128 P)
    (prepend_row 5 [2, 0, 0, 0, 5] 4 (r179 P)
    (prepend_row (-10) [3, 0, 0, 0, 5] 3 (r200 P)
    (prepend_row 10 [4, 0, 0, 0, 5] 2 (r211 P)
    (prepend_row (-5) [5, 0, 0, 0, 5] 1 (r218 P)
    (prepend_row 1 [6, 0, 0, 0, 5] 0 (r219 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 5] 5) t
  exact u

private theorem r221 : Row P [0, 0, 0, 0, 5] 6
    ⟨226, 11525, 292420,
    -72690, 1591860, -721060,
    212, 34845, -1328207,
    214996, -5⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 4] 6 (r125 P)
    (prepend_row 6 [1, 0, 0, 0, 5] 5 (r220 P)
    (prepend_row (-15) [2, 0, 0, 0, 5] 4 (r179 P)
    (prepend_row 20 [3, 0, 0, 0, 5] 3 (r200 P)
    (prepend_row (-15) [4, 0, 0, 0, 5] 2 (r211 P)
    (prepend_row 6 [5, 0, 0, 0, 5] 1 (r218 P)
    (prepend_row (-1) [6, 0, 0, 0, 5] 0 (r219 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 5] 6) t
  exact u

private theorem r222 : Row P [0, 0, 0, 1, 6] 4
    ⟨0, 12, 1098,
    -66, 23184, -2828,
    98871, 30, -18996,
    813, 0⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 6] 4 (r130 P)
    (prepend_row 4 [2, 0, 0, 0, 6] 3 (r181 P)
    (prepend_row (-6) [3, 0, 0, 0, 6] 2 (r202 P)
    (prepend_row 4 [4, 0, 0, 0, 6] 1 (r213 P)
    (prepend_row (-1) [5, 0, 0, 0, 6] 0 (r219 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 6] 4) t
  exact u

private theorem r223 : Row P [0, 0, 0, 0, 6] 5
    ⟨1, 160, 8130,
    -965, 119785, -21740,
    403572, 470, -104242,
    6656, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 5] 5 (r128 P)
    (prepend_row 5 [1, 0, 0, 0, 6] 4 (r222 P)
    (prepend_row (-10) [2, 0, 0, 0, 6] 3 (r181 P)
    (prepend_row 10 [3, 0, 0, 0, 6] 2 (r202 P)
    (prepend_row (-5) [4, 0, 0, 0, 6] 1 (r213 P)
    (prepend_row 1 [5, 0, 0, 0, 6] 0 (r219 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 6] 5) t
  exact u

private theorem r224 : Row P [0, 0, 0, 1, 7] 3
    ⟨0, 0, 11,
    0, 702, -30,
    9087, 0, -603,
    9, 17535⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 7] 3 (r132 P)
    (prepend_row 3 [2, 0, 0, 0, 7] 2 (r183 P)
    (prepend_row (-3) [3, 0, 0, 0, 7] 1 (r204 P)
    (prepend_row 1 [4, 0, 0, 0, 7] 0 (r214 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 7] 3) t
  exact u

private theorem r225 : Row P [0, 0, 0, 0, 7] 4
    ⟨0, 1, 128,
    -6, 4284, -364,
    38976, 3, -3907,
    116, 59895⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 6] 4 (r130 P)
    (prepend_row 4 [1, 0, 0, 0, 7] 3 (r224 P)
    (prepend_row (-6) [2, 0, 0, 0, 7] 2 (r183 P)
    (prepend_row 4 [3, 0, 0, 0, 7] 1 (r204 P)
    (prepend_row (-1) [4, 0, 0, 0, 7] 0 (r214 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 7] 4) t
  exact u

private theorem r226 : Row P [0, 0, 0, 1, 8] 2
    ⟨0, 0, 0,
    0, 10, 0,
    393, 0, -9,
    0, 2316⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 8] 2 (r134 P)
    (prepend_row 2 [2, 0, 0, 0, 8] 1 (r185 P)
    (prepend_row (-1) [3, 0, 0, 0, 8] 0 (r205 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 8] 2) t
  exact u

private theorem r227 : Row P [0, 0, 0, 0, 8] 3
    ⟨0, 0, 1,
    0, 90, -3,
    1866, 0, -86,
    1, 7791⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 7] 3 (r132 P)
    (prepend_row 3 [1, 0, 0, 0, 8] 2 (r226 P)
    (prepend_row (-3) [2, 0, 0, 0, 8] 1 (r185 P)
    (prepend_row 1 [3, 0, 0, 0, 8] 0 (r205 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 8] 3) t
  exact u

private theorem r228 : Row P [0, 0, 0, 1, 9] 1
    ⟨0, 0, 0,
    0, 0, 0,
    9, 0, 0,
    0, 162⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 9] 1 (r136 P)
    (prepend_row 1 [2, 0, 0, 0, 9] 0 (r186 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 9] 1) t
  exact u

private theorem r229 : Row P [0, 0, 0, 0, 9] 2
    ⟨0, 0, 0,
    0, 1, 0,
    56, 0, -1,
    0, 536⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 8] 2 (r134 P)
    (prepend_row 2 [1, 0, 0, 0, 9] 1 (r228 P)
    (prepend_row (-1) [2, 0, 0, 0, 9] 0 (r186 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 9] 2) t
  exact u

private theorem r230 : Row P [0, 0, 0, 1, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 8⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 10] 0 (r137 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 10] 0) t
  exact u

private theorem r231 : Row P [0, 0, 0, 0, 10] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 26⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 9] 1 (r136 P)
    (prepend_row 1 [1, 0, 0, 0, 10] 0 (r230 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 10] 1) t
  exact u

private theorem r232 : Row P [0, 0, 0, 0, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 10] 0 (r137 P)
    (done_row P))
  have u := assemble (string_row P [0, 0, 0, 11] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r233 : Row P [0, 0, 0, 0, 1] 10
    ⟨733292028, -8770457850, 8870385480,
    20685669480, -4873228155, -20545457280,
    1380664960, -5332656420, 3679121730,
    2491016160, -157002559⟩ := by
  have t := (prepend_row 8 [0, 0, 0, 0] 10 (r139 P)
    (prepend_row 10 [2, 0, 0, 0, 0] 9 (r188 P)
    (prepend_row (-45) [3, 0, 0, 0, 0] 8 (r207 P)
    (prepend_row 120 [4, 0, 0, 0, 0] 7 (r216 P)
    (prepend_row (-210) [5, 0, 0, 0, 0] 6 (r221 P)
    (prepend_row 252 [6, 0, 0, 0, 0] 5 (r223 P)
    (prepend_row (-210) [7, 0, 0, 0, 0] 4 (r225 P)
    (prepend_row 120 [8, 0, 0, 0, 0] 3 (r227 P)
    (prepend_row (-45) [9, 0, 0, 0, 0] 2 (r229 P)
    (prepend_row 10 [10, 0, 0, 0, 0] 1 (r231 P)
    (prepend_row (-1) [11, 0, 0, 0, 0] 0 (r232 P)
    (done_row P))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0] 10) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r234 : Row P [0, 0, 0, 0, 0] 11
    ⟨5561121258, -68907091770, 71850480735,
    169135319760, -40728710165, -174077463285,
    11946224884, -45632399670, 32365940090,
    21999252825, -1414251299⟩ := by
  have t := (prepend_row 11 [1, 0, 0, 0, 0] 10 (r233 P)
    (prepend_row (-55) [2, 0, 0, 0, 0] 9 (r188 P)
    (prepend_row 165 [3, 0, 0, 0, 0] 8 (r207 P)
    (prepend_row (-330) [4, 0, 0, 0, 0] 7 (r216 P)
    (prepend_row 462 [5, 0, 0, 0, 0] 6 (r221 P)
    (prepend_row (-462) [6, 0, 0, 0, 0] 5 (r223 P)
    (prepend_row 330 [7, 0, 0, 0, 0] 4 (r225 P)
    (prepend_row (-165) [8, 0, 0, 0, 0] 3 (r227 P)
    (prepend_row 55 [9, 0, 0, 0, 0] 2 (r229 P)
    (prepend_row (-11) [10, 0, 0, 0, 0] 1 (r231 P)
    (prepend_row 1 [11, 0, 0, 0, 0] 0 (r232 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0] 11) t
  exact u

private theorem r235 : Row P [1, 2, 2, 2, 2, 2] 1
    ⟨10, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [2, 2, 2, 2, 2] 1 (r1 P)
    (prepend_row 1 [2, 2, 2, 2, 2, 2] 0 (top0 P)
    (done_row P)))
  have u := assemble (dilaton_row P [2, 2, 2, 2, 2] 1) t
  exact u

private theorem r236 : Row P [0, 2, 2, 2, 2, 2] 2
    ⟨69, -45, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 2, 2] 2 (r140 P)
    (prepend_row 1 [2, 1, 2, 2, 2] 2 (r140 P)
    (prepend_row 1 [2, 2, 1, 2, 2] 2 (r140 P)
    (prepend_row 1 [2, 2, 2, 1, 2] 2 (r140 P)
    (prepend_row 1 [2, 2, 2, 2, 1] 2 (r140 P)
    (prepend_row 2 [1, 2, 2, 2, 2, 2] 1 (r235 P)
    (prepend_row (-1) [2, 2, 2, 2, 2, 2] 0 (top0 P)
    (done_row P))))))))
  have u := assemble (string_row P [2, 2, 2, 2, 2] 2) t
  exact u

private theorem r237 : Row P [1, 2, 2, 2, 2, 3] 0
    ⟨0, 9, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [2, 2, 2, 2, 3] 0 (top1 P)
    (done_row P))
  have u := assemble (dilaton_row P [2, 2, 2, 2, 3] 0) t
  exact u

private theorem r238 : Row P [0, 2, 2, 2, 2, 3] 1
    ⟨1, 45, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 2, 3] 1 (r142 P)
    (prepend_row 1 [2, 1, 2, 2, 3] 1 (r142 P)
    (prepend_row 1 [2, 2, 1, 2, 3] 1 (r142 P)
    (prepend_row 1 [2, 2, 2, 1, 3] 1 (r142 P)
    (prepend_row 1 [2, 2, 2, 2, 2] 1 (r1 P)
    (prepend_row 1 [1, 2, 2, 2, 2, 3] 0 (r237 P)
    (done_row P)))))))
  have u := assemble (string_row P [2, 2, 2, 2, 3] 1) t
  exact u

private theorem r239 : Row P [0, 2, 2, 2, 2, 4] 0
    ⟨0, 1, 32,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 2, 4] 0 (r144 P)
    (prepend_row 1 [2, 1, 2, 2, 4] 0 (r144 P)
    (prepend_row 1 [2, 2, 1, 2, 4] 0 (r144 P)
    (prepend_row 1 [2, 2, 2, 1, 4] 0 (r144 P)
    (prepend_row 1 [2, 2, 2, 2, 3] 0 (top1 P)
    (done_row P))))))
  have u := assemble (string_row P [2, 2, 2, 2, 4] 0) t
  exact u

private theorem r240 : Row P [0, 1, 2, 2, 2, 2] 3
    ⟨807, -1475, 320,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 2, 2, 2, 2] 3 (r141 P)
    (prepend_row 3 [2, 0, 2, 2, 2, 2] 2 (r236 P)
    (prepend_row (-3) [3, 0, 2, 2, 2, 2] 1 (r238 P)
    (prepend_row 1 [4, 0, 2, 2, 2, 2] 0 (r239 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 2] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r241 : Row P [0, 0, 2, 2, 2, 2] 4
    ⟨5914, -16931, 6332,
    2880, -756, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2] 4 (r147 P)
    (prepend_row 1 [0, 2, 1, 2, 2] 4 (r147 P)
    (prepend_row 1 [0, 2, 2, 1, 2] 4 (r147 P)
    (prepend_row 1 [0, 2, 2, 2, 1] 4 (r147 P)
    (prepend_row 4 [1, 0, 2, 2, 2, 2] 3 (r240 P)
    (prepend_row (-6) [2, 0, 2, 2, 2, 2] 2 (r236 P)
    (prepend_row 4 [3, 0, 2, 2, 2, 2] 1 (r238 P)
    (prepend_row (-1) [4, 0, 2, 2, 2, 2] 0 (r239 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2] 4) t
  exact u

private theorem r242 : Row P [0, 2, 2, 2, 3, 3] 0
    ⟨0, 2, 0,
    24, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 3, 3] 0 (r149 P)
    (prepend_row 1 [2, 1, 2, 3, 3] 0 (r149 P)
    (prepend_row 1 [2, 2, 1, 3, 3] 0 (r149 P)
    (prepend_row 1 [2, 2, 2, 2, 3] 0 (top1 P)
    (prepend_row 1 [2, 2, 2, 3, 2] 0 (top1 P)
    (done_row P))))))
  have u := assemble (string_row P [2, 2, 2, 3, 3] 0) t
  exact u

private theorem r243 : Row P [0, 1, 2, 2, 2, 3] 2
    ⟨11, 475, 0,
    -240, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 2, 2, 2, 3] 2 (r143 P)
    (prepend_row 2 [2, 0, 2, 2, 2, 3] 1 (r238 P)
    (prepend_row (-1) [3, 0, 2, 2, 2, 3] 0 (r242 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 3] 2) t
  exact u

private theorem r244 : Row P [0, 0, 2, 2, 2, 3] 3
    ⟨130, 2463, 59,
    -2829, 0, 378,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 3] 3 (r152 P)
    (prepend_row 1 [0, 2, 1, 2, 3] 3 (r152 P)
    (prepend_row 1 [0, 2, 2, 1, 3] 3 (r152 P)
    (prepend_row 1 [0, 2, 2, 2, 2] 3 (r141 P)
    (prepend_row 3 [1, 0, 2, 2, 2, 3] 2 (r243 P)
    (prepend_row (-3) [2, 0, 2, 2, 2, 3] 1 (r238 P)
    (prepend_row 1 [3, 0, 2, 2, 2, 3] 0 (r242 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 3] 3) t
  exact u

private theorem r245 : Row P [0, 1, 2, 2, 2, 4] 1
    ⟨0, 10, 320,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 2, 2, 2, 4] 1 (r145 P)
    (prepend_row 1 [2, 0, 2, 2, 2, 4] 0 (r239 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 4] 1) t
  exact u

private theorem r246 : Row P [0, 0, 2, 2, 2, 4] 2
    ⟨1, 92, 1541,
    -51, 0, -378,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 4] 2 (r154 P)
    (prepend_row 1 [0, 2, 1, 2, 4] 2 (r154 P)
    (prepend_row 1 [0, 2, 2, 1, 4] 2 (r154 P)
    (prepend_row 1 [0, 2, 2, 2, 3] 2 (r143 P)
    (prepend_row 2 [1, 0, 2, 2, 2, 4] 1 (r245 P)
    (prepend_row (-1) [2, 0, 2, 2, 2, 4] 0 (r239 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 2, 2, 4] 2) t
  exact u

private theorem r247 : Row P [0, 1, 2, 2, 2, 5] 0
    ⟨0, 0, 9,
    0, 189, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 2, 2, 2, 5] 0 (r146 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 5] 0) t
  exact u

private theorem r248 : Row P [0, 0, 2, 2, 2, 5] 1
    ⟨0, 1, 68,
    0, 756, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 5] 1 (r156 P)
    (prepend_row 1 [0, 2, 1, 2, 5] 1 (r156 P)
    (prepend_row 1 [0, 2, 2, 1, 5] 1 (r156 P)
    (prepend_row 1 [0, 2, 2, 2, 4] 1 (r145 P)
    (prepend_row 1 [1, 0, 2, 2, 2, 5] 0 (r247 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 2, 2, 5] 1) t
  exact u

private theorem r249 : Row P [0, 0, 2, 2, 2, 6] 0
    ⟨0, 0, 1,
    0, 45, 0,
    288, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 6] 0 (r158 P)
    (prepend_row 1 [0, 2, 1, 2, 6] 0 (r158 P)
    (prepend_row 1 [0, 2, 2, 1, 6] 0 (r158 P)
    (prepend_row 1 [0, 2, 2, 2, 5] 0 (r146 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 2, 2, 2, 6] 0) t
  exact u

private theorem r250 : Row P [0, 0, 1, 2, 2, 2] 5
    ⟨76880, -344485, 181780,
    167190, -41130, -41580,
    2880, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 2, 2] 5 (r148 P)
    (prepend_row 5 [2, 0, 0, 2, 2, 2] 4 (r241 P)
    (prepend_row (-10) [3, 0, 0, 2, 2, 2] 3 (r244 P)
    (prepend_row 10 [4, 0, 0, 2, 2, 2] 2 (r246 P)
    (prepend_row (-5) [5, 0, 0, 2, 2, 2] 1 (r248 P)
    (prepend_row 1 [6, 0, 0, 2, 2, 2] 0 (r249 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r251 : Row P [0, 0, 0, 2, 2, 2] 6
    ⟨581795, -3168114, 1977372,
    2297025, -580446, -953190,
    68130, -62370, 43200,
    28800, -1890⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2] 6 (r161 P)
    (prepend_row 1 [0, 0, 2, 1, 2] 6 (r161 P)
    (prepend_row 1 [0, 0, 2, 2, 1] 6 (r161 P)
    (prepend_row 6 [1, 0, 0, 2, 2, 2] 5 (r250 P)
    (prepend_row (-15) [2, 0, 0, 2, 2, 2] 4 (r241 P)
    (prepend_row 20 [3, 0, 0, 2, 2, 2] 3 (r244 P)
    (prepend_row (-15) [4, 0, 0, 2, 2, 2] 2 (r246 P)
    (prepend_row 6 [5, 0, 0, 2, 2, 2] 1 (r248 P)
    (prepend_row (-1) [6, 0, 0, 2, 2, 2] 0 (r249 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2] 6) t
  exact u

private theorem r252 : Row P [0, 1, 2, 2, 3, 3] 1
    ⟨0, 20, 0,
    240, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 2, 2, 3, 3] 1 (r150 P)
    (prepend_row 1 [2, 0, 2, 2, 3, 3] 0 (r242 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 2, 2, 3, 3] 1) t
  exact u

private theorem r253 : Row P [0, 0, 2, 2, 3, 3] 2
    ⟨2, 164, 0,
    834, 0, 0,
    0, -126, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 3, 3] 2 (r164 P)
    (prepend_row 1 [0, 2, 1, 3, 3] 2 (r164 P)
    (prepend_row 1 [0, 2, 2, 2, 3] 2 (r143 P)
    (prepend_row 1 [0, 2, 2, 3, 2] 2 (r143 P)
    (prepend_row 2 [1, 0, 2, 2, 3, 3] 1 (r252 P)
    (prepend_row (-1) [2, 0, 2, 2, 3, 3] 0 (r242 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 2, 3, 3] 2) t
  exact u

private theorem r254 : Row P [0, 1, 2, 2, 3, 4] 0
    ⟨0, 0, 9,
    9, 0, 126,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 2, 2, 3, 4] 0 (r151 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 2, 3, 4] 0) t
  exact u

private theorem r255 : Row P [0, 0, 2, 2, 3, 4] 1
    ⟨0, 3, 59,
    51, 0, 378,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 3, 4] 1 (r166 P)
    (prepend_row 1 [0, 2, 1, 3, 4] 1 (r166 P)
    (prepend_row 1 [0, 2, 2, 2, 4] 1 (r145 P)
    (prepend_row 1 [0, 2, 2, 3, 3] 1 (r150 P)
    (prepend_row 1 [1, 0, 2, 2, 3, 4] 0 (r254 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 2, 3, 4] 1) t
  exact u

private theorem r256 : Row P [0, 0, 2, 2, 3, 5] 0
    ⟨0, 0, 2,
    1, 37, 30,
    0, 0, 96,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 3, 5] 0 (r168 P)
    (prepend_row 1 [0, 2, 1, 3, 5] 0 (r168 P)
    (prepend_row 1 [0, 2, 2, 2, 5] 0 (r146 P)
    (prepend_row 1 [0, 2, 2, 3, 4] 0 (r151 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 2, 2, 3, 5] 0) t
  exact u

private theorem r257 : Row P [0, 0, 1, 2, 2, 3] 4
    ⟨1624, 26700, 2576,
    -62728, -370, 16332,
    0, 4158, -960,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 2, 3] 4 (r153 P)
    (prepend_row 4 [2, 0, 0, 2, 2, 3] 3 (r244 P)
    (prepend_row (-6) [3, 0, 0, 2, 2, 3] 2 (r253 P)
    (prepend_row 4 [4, 0, 0, 2, 2, 3] 1 (r255 P)
    (prepend_row (-1) [5, 0, 0, 2, 2, 3] 0 (r256 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 3] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r258 : Row P [0, 0, 0, 2, 2, 3] 5
    ⟨15296, 123320, 39448,
    -442074, -9212, 143618,
    630, 58110, -14070,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 3] 5 (r171 P)
    (prepend_row 1 [0, 0, 2, 1, 3] 5 (r171 P)
    (prepend_row 1 [0, 0, 2, 2, 2] 5 (r148 P)
    (prepend_row 5 [1, 0, 0, 2, 2, 3] 4 (r257 P)
    (prepend_row (-10) [2, 0, 0, 2, 2, 3] 3 (r244 P)
    (prepend_row 10 [3, 0, 0, 2, 2, 3] 2 (r253 P)
    (prepend_row (-5) [4, 0, 0, 2, 2, 3] 1 (r255 P)
    (prepend_row 1 [5, 0, 0, 2, 2, 3] 0 (r256 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 3] 5) t
  exact u

private theorem r259 : Row P [0, 0, 2, 2, 4, 4] 0
    ⟨0, 0, 2,
    2, 0, 60,
    0, 0, 0,
    96, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 4, 4] 0 (r173 P)
    (prepend_row 1 [0, 2, 1, 4, 4] 0 (r173 P)
    (prepend_row 1 [0, 2, 2, 3, 4] 0 (r151 P)
    (prepend_row 1 [0, 2, 2, 4, 3] 0 (r151 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 2, 2, 4, 4] 0) t
  exact u

private theorem r260 : Row P [0, 0, 1, 2, 2, 4] 3
    ⟨12, 1041, 17273,
    -1663, 0, -11874,
    0, 0, 0,
    960, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 2, 4] 3 (r155 P)
    (prepend_row 3 [2, 0, 0, 2, 2, 4] 2 (r246 P)
    (prepend_row (-3) [3, 0, 0, 2, 2, 4] 1 (r255 P)
    (prepend_row 1 [4, 0, 0, 2, 2, 4] 0 (r259 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 4] 3) t
  exact u

private theorem r261 : Row P [0, 0, 0, 2, 2, 4] 4
    ⟨190, 7488, 91206,
    -17595, -55, -84804,
    0, 1278, -330,
    11190, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 4] 4 (r176 P)
    (prepend_row 1 [0, 0, 2, 1, 4] 4 (r176 P)
    (prepend_row 1 [0, 0, 2, 2, 3] 4 (r153 P)
    (prepend_row 4 [1, 0, 0, 2, 2, 4] 3 (r260 P)
    (prepend_row (-6) [2, 0, 0, 2, 2, 4] 2 (r246 P)
    (prepend_row 4 [3, 0, 0, 2, 2, 4] 1 (r255 P)
    (prepend_row (-1) [4, 0, 0, 2, 2, 4] 0 (r259 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 4] 4) t
  exact u

private theorem r262 : Row P [0, 0, 1, 2, 2, 5] 2
    ⟨0, 11, 728,
    -10, 7946, -300,
    0, 0, -960,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 2, 5] 2 (r157 P)
    (prepend_row 2 [2, 0, 0, 2, 2, 5] 1 (r248 P)
    (prepend_row (-1) [3, 0, 0, 2, 2, 5] 0 (r256 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 5] 2) t
  exact u

private theorem r263 : Row P [0, 0, 0, 2, 2, 5] 3
    ⟨1, 138, 4783,
    -240, 36037, -3690,
    0, 0, -8310,
    330, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 5] 3 (r178 P)
    (prepend_row 1 [0, 0, 2, 1, 5] 3 (r178 P)
    (prepend_row 1 [0, 0, 2, 2, 4] 3 (r155 P)
    (prepend_row 3 [1, 0, 0, 2, 2, 5] 2 (r262 P)
    (prepend_row (-3) [2, 0, 0, 2, 2, 5] 1 (r248 P)
    (prepend_row 1 [3, 0, 0, 2, 2, 5] 0 (r256 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 5] 3) t
  exact u

private theorem r264 : Row P [0, 0, 1, 2, 2, 6] 1
    ⟨0, 0, 10,
    0, 450, 0,
    2880, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 2, 6] 1 (r159 P)
    (prepend_row 1 [2, 0, 0, 2, 2, 6] 0 (r249 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 6] 1) t
  exact u

private theorem r265 : Row P [0, 0, 0, 2, 2, 6] 2
    ⟨0, 1, 105,
    -1, 2438, -48,
    10890, 0, -330,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 6] 2 (r180 P)
    (prepend_row 1 [0, 0, 2, 1, 6] 2 (r180 P)
    (prepend_row 1 [0, 0, 2, 2, 5] 2 (r157 P)
    (prepend_row 2 [1, 0, 0, 2, 2, 6] 1 (r264 P)
    (prepend_row (-1) [2, 0, 0, 2, 2, 6] 0 (r249 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 2, 6] 2) t
  exact u

private theorem r266 : Row P [0, 0, 1, 2, 2, 7] 0
    ⟨0, 0, 0,
    0, 9, 0,
    234, 0, 0,
    0, 630⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 2, 7] 0 (r160 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 7] 0) t
  exact u

private theorem r267 : Row P [0, 0, 0, 2, 2, 7] 1
    ⟨0, 0, 1,
    0, 72, 0,
    990, 0, 0,
    0, 1890⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 7] 1 (r182 P)
    (prepend_row 1 [0, 0, 2, 1, 7] 1 (r182 P)
    (prepend_row 1 [0, 0, 2, 2, 6] 1 (r159 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 7] 0 (r266 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 2, 7] 1) t
  exact u

private theorem r268 : Row P [0, 0, 0, 2, 2, 8] 0
    ⟨0, 0, 0,
    0, 1, 0,
    42, 0, 0,
    0, 246⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 8] 0 (r184 P)
    (prepend_row 1 [0, 0, 2, 1, 8] 0 (r184 P)
    (prepend_row 1 [0, 0, 2, 2, 7] 0 (r160 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 2, 2, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r269 : Row P [0, 0, 0, 1, 2, 2] 7
    ⟨8193605, -58695378, 43172346,
    66968244, -15977595, -39653208,
    2681700, -5138910, 3425520,
    2292150, -143070⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 2, 2] 7 (r162 P)
    (prepend_row 7 [2, 0, 0, 0, 2, 2] 6 (r251 P)
    (prepend_row (-21) [3, 0, 0, 0, 2, 2] 5 (r258 P)
    (prepend_row 35 [4, 0, 0, 0, 2, 2] 4 (r261 P)
    (prepend_row (-35) [5, 0, 0, 0, 2, 2] 3 (r263 P)
    (prepend_row 21 [6, 0, 0, 0, 2, 2] 2 (r265 P)
    (prepend_row (-7) [7, 0, 0, 0, 2, 2] 1 (r267 P)
    (prepend_row 1 [8, 0, 0, 0, 2, 2] 0 (r268 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r270 : Row P [0, 0, 0, 0, 2, 2] 8
    ⟨63676396, -504608188, 402233504,
    673035790, -164798687, -458830680,
    31899860, -71448300, 49453740,
    33215700, -2140370⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2] 8 (r187 P)
    (prepend_row 1 [0, 0, 0, 2, 1] 8 (r187 P)
    (prepend_row 8 [1, 0, 0, 0, 2, 2] 7 (r269 P)
    (prepend_row (-28) [2, 0, 0, 0, 2, 2] 6 (r251 P)
    (prepend_row 56 [3, 0, 0, 0, 2, 2] 5 (r258 P)
    (prepend_row (-70) [4, 0, 0, 0, 2, 2] 4 (r261 P)
    (prepend_row 56 [5, 0, 0, 0, 2, 2] 3 (r263 P)
    (prepend_row (-28) [6, 0, 0, 0, 2, 2] 2 (r265 P)
    (prepend_row 8 [7, 0, 0, 0, 2, 2] 1 (r267 P)
    (prepend_row (-1) [8, 0, 0, 0, 2, 2] 0 (r268 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2] 8) t
  exact u

private theorem r271 : Row P [0, 1, 2, 3, 3, 3] 0
    ⟨0, 0, 0,
    27, 0, 0,
    0, 63, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 2, 3, 3, 3] 0 (r163 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 3, 3, 3] 0) t
  exact u

private theorem r272 : Row P [0, 0, 2, 3, 3, 3] 1
    ⟨0, 6, 0,
    126, 0, 0,
    0, 126, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 3, 3, 3] 1 (r189 P)
    (prepend_row 1 [0, 2, 2, 3, 3] 1 (r150 P)
    (prepend_row 1 [0, 2, 3, 2, 3] 1 (r150 P)
    (prepend_row 1 [0, 2, 3, 3, 2] 1 (r150 P)
    (prepend_row 1 [1, 0, 2, 3, 3, 3] 0 (r271 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 3, 3, 3] 1) t
  exact u

private theorem r273 : Row P [0, 0, 2, 3, 3, 4] 0
    ⟨0, 0, 2,
    5, 0, 44,
    0, 15, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 3, 3, 4] 0 (r191 P)
    (prepend_row 1 [0, 2, 2, 3, 4] 0 (r151 P)
    (prepend_row 1 [0, 2, 3, 2, 4] 0 (r151 P)
    (prepend_row 1 [0, 2, 3, 3, 3] 0 (r163 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 2, 3, 3, 4] 0) t
  exact u

private theorem r274 : Row P [0, 0, 1, 2, 3, 3] 3
    ⟨24, 1842, 20,
    7412, 0, 440,
    0, -4008, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 3, 3] 3 (r165 P)
    (prepend_row 3 [2, 0, 0, 2, 3, 3] 2 (r253 P)
    (prepend_row (-3) [3, 0, 0, 2, 3, 3] 1 (r272 P)
    (prepend_row 1 [4, 0, 0, 2, 3, 3] 0 (r273 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 2, 3, 3] 3) t
  exact u

private theorem r275 : Row P [0, 0, 0, 2, 3, 3] 4
    ⟨356, 12012, 626,
    18549, -92, 6404,
    0, -20916, -300,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 3] 4 (r194 P)
    (prepend_row 1 [0, 0, 2, 2, 3] 4 (r153 P)
    (prepend_row 1 [0, 0, 2, 3, 2] 4 (r153 P)
    (prepend_row 4 [1, 0, 0, 2, 3, 3] 3 (r274 P)
    (prepend_row (-6) [2, 0, 0, 2, 3, 3] 2 (r253 P)
    (prepend_row 4 [3, 0, 0, 2, 3, 3] 1 (r272 P)
    (prepend_row (-1) [4, 0, 0, 2, 3, 3] 0 (r273 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 3, 3] 4) t
  exact u

private theorem r276 : Row P [0, 0, 1, 2, 3, 4] 2
    ⟨0, 33, 629,
    511, 0, 3718,
    0, -150, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 3, 4] 2 (r167 P)
    (prepend_row 2 [2, 0, 0, 2, 3, 4] 1 (r255 P)
    (prepend_row (-1) [3, 0, 0, 2, 3, 4] 0 (r273 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 2, 3, 4] 2) t
  exact u

private theorem r277 : Row P [0, 0, 0, 2, 3, 4] 3
    ⟨3, 361, 3728,
    2232, 0, 11926,
    0, -1230, 0,
    150, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 4] 3 (r197 P)
    (prepend_row 1 [0, 0, 2, 2, 4] 3 (r155 P)
    (prepend_row 1 [0, 0, 2, 3, 3] 3 (r165 P)
    (prepend_row 3 [1, 0, 0, 2, 3, 4] 2 (r276 P)
    (prepend_row (-3) [2, 0, 0, 2, 3, 4] 1 (r255 P)
    (prepend_row 1 [3, 0, 0, 2, 3, 4] 0 (r273 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 3, 4] 3) t
  exact u

private theorem r278 : Row P [0, 0, 1, 2, 3, 5] 1
    ⟨0, 0, 20,
    10, 370, 300,
    0, 0, 960,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 3, 5] 1 (r169 P)
    (prepend_row 1 [2, 0, 0, 2, 3, 5] 0 (r256 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 3, 5] 1) t
  exact u

private theorem r279 : Row P [0, 0, 0, 2, 3, 5] 2
    ⟨0, 4, 181,
    74, 1774, 1138,
    0, -24, 2580,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 5] 2 (r199 P)
    (prepend_row 1 [0, 0, 2, 2, 5] 2 (r157 P)
    (prepend_row 1 [0, 0, 2, 3, 4] 2 (r167 P)
    (prepend_row 2 [1, 0, 0, 2, 3, 5] 1 (r278 P)
    (prepend_row (-1) [2, 0, 0, 2, 3, 5] 0 (r256 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 3, 5] 2) t
  exact u

private theorem r280 : Row P [0, 0, 1, 2, 3, 6] 0
    ⟨0, 0, 0,
    0, 18, 9,
    171, 0, 117,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 3, 6] 0 (r170 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 3, 6] 0) t
  exact u

private theorem r281 : Row P [0, 0, 0, 2, 3, 6] 1
    ⟨0, 0, 3,
    1, 118, 48,
    630, 0, 330,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 6] 1 (r201 P)
    (prepend_row 1 [0, 0, 2, 2, 6] 1 (r159 P)
    (prepend_row 1 [0, 0, 2, 3, 5] 1 (r169 P)
    (prepend_row 1 [1, 0, 0, 2, 3, 6] 0 (r280 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 3, 6] 1) t
  exact u

private theorem r282 : Row P [0, 0, 0, 2, 3, 7] 0
    ⟨0, 0, 0,
    0, 3, 1,
    61, 0, 21,
    0, 110⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 7] 0 (r203 P)
    (prepend_row 1 [0, 0, 2, 2, 7] 0 (r160 P)
    (prepend_row 1 [0, 0, 2, 3, 6] 0 (r170 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 2, 3, 7] 0) t
  exact u

private theorem r283 : Row P [0, 0, 0, 1, 2, 3] 6
    ⟨208410, 1168370, 945388,
    -7506249, -312942, 2964838,
    40970, 1993830, -447330,
    16500, -1100⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 2, 3] 6 (r172 P)
    (prepend_row 6 [2, 0, 0, 0, 2, 3] 5 (r258 P)
    (prepend_row (-15) [3, 0, 0, 0, 2, 3] 4 (r275 P)
    (prepend_row 20 [4, 0, 0, 0, 2, 3] 3 (r277 P)
    (prepend_row (-15) [5, 0, 0, 0, 2, 3] 2 (r279 P)
    (prepend_row 6 [6, 0, 0, 0, 2, 3] 1 (r281 P)
    (prepend_row (-1) [7, 0, 0, 0, 2, 3] 0 (r282 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r284 : Row P [0, 0, 0, 0, 2, 3] 7
    ⟨1823605, 2592065, 10150854,
    -45465007, -3827253, 17937291,
    624320, 15417171, -3315590,
    409150, -28130⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3] 7 (r206 P)
    (prepend_row 1 [0, 0, 0, 2, 2] 7 (r162 P)
    (prepend_row 7 [1, 0, 0, 0, 2, 3] 6 (r283 P)
    (prepend_row (-21) [2, 0, 0, 0, 2, 3] 5 (r258 P)
    (prepend_row 35 [3, 0, 0, 0, 2, 3] 4 (r275 P)
    (prepend_row (-35) [4, 0, 0, 0, 2, 3] 3 (r277 P)
    (prepend_row 21 [5, 0, 0, 0, 2, 3] 2 (r279 P)
    (prepend_row (-7) [6, 0, 0, 0, 2, 3] 1 (r281 P)
    (prepend_row 1 [7, 0, 0, 0, 2, 3] 0 (r282 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3] 7) t
  exact u

private theorem r285 : Row P [0, 0, 1, 2, 4, 4] 1
    ⟨0, 0, 20,
    20, 0, 600,
    0, 0, 0,
    960, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 4, 4] 1 (r174 P)
    (prepend_row 1 [2, 0, 0, 2, 4, 4] 0 (r259 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 4, 4] 1) t
  exact u

private theorem r286 : Row P [0, 0, 0, 2, 4, 4] 2
    ⟨0, 6, 172,
    150, 0, 2354,
    0, -48, 0,
    2730, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 4, 4] 2 (r208 P)
    (prepend_row 1 [0, 0, 2, 3, 4] 2 (r167 P)
    (prepend_row 1 [0, 0, 2, 4, 3] 2 (r167 P)
    (prepend_row 2 [1, 0, 0, 2, 4, 4] 1 (r285 P)
    (prepend_row (-1) [2, 0, 0, 2, 4, 4] 0 (r259 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 4, 4] 2) t
  exact u

private theorem r287 : Row P [0, 0, 1, 2, 4, 5] 0
    ⟨0, 0, 0,
    0, 9, 27,
    0, 0, 117,
    117, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 2, 4, 5] 0 (r175 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 4, 5] 0) t
  exact u

private theorem r288 : Row P [0, 0, 0, 2, 4, 5] 1
    ⟨0, 0, 4,
    3, 55, 144,
    0, 0, 330,
    330, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 4, 5] 1 (r210 P)
    (prepend_row 1 [0, 0, 2, 3, 5] 1 (r169 P)
    (prepend_row 1 [0, 0, 2, 4, 4] 1 (r174 P)
    (prepend_row 1 [1, 0, 0, 2, 4, 5] 0 (r287 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 4, 5] 1) t
  exact u

private theorem r289 : Row P [0, 0, 0, 2, 4, 6] 0
    ⟨0, 0, 0,
    0, 3, 4,
    27, 0, 42,
    21, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 4, 6] 0 (r212 P)
    (prepend_row 1 [0, 0, 2, 3, 6] 0 (r170 P)
    (prepend_row 1 [0, 0, 2, 4, 5] 0 (r175 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 2, 4, 6] 0) t
  exact u

private theorem r290 : Row P [0, 0, 0, 1, 2, 4] 5
    ⟨2522, 88610, 1116240,
    -339525, -2995, -1591060,
    270, 71400, -17730,
    311160, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 2, 4] 5 (r177 P)
    (prepend_row 5 [2, 0, 0, 0, 2, 4] 4 (r261 P)
    (prepend_row (-10) [3, 0, 0, 0, 2, 4] 3 (r277 P)
    (prepend_row 10 [4, 0, 0, 0, 2, 4] 2 (r286 P)
    (prepend_row (-5) [5, 0, 0, 0, 2, 4] 1 (r288 P)
    (prepend_row 1 [6, 0, 0, 0, 2, 4] 0 (r289 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 4] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r291 : Row P [0, 0, 0, 0, 2, 4] 6
    ⟨28215, 561145, 6390167,
    -2665701, -51168, -9771743,
    6905, 723345, -184440,
    2208270, -155⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 4] 6 (r215 P)
    (prepend_row 1 [0, 0, 0, 2, 3] 6 (r172 P)
    (prepend_row 6 [1, 0, 0, 0, 2, 4] 5 (r290 P)
    (prepend_row (-15) [2, 0, 0, 0, 2, 4] 4 (r261 P)
    (prepend_row 20 [3, 0, 0, 0, 2, 4] 3 (r277 P)
    (prepend_row (-15) [4, 0, 0, 0, 2, 4] 2 (r286 P)
    (prepend_row 6 [5, 0, 0, 0, 2, 4] 1 (r288 P)
    (prepend_row (-1) [6, 0, 0, 0, 2, 4] 0 (r289 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 4] 6) t
  exact u

private theorem r292 : Row P [0, 0, 0, 2, 5, 5] 0
    ⟨0, 0, 0,
    0, 2, 6,
    0, 0, 42,
    42, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 5, 5] 0 (r217 P)
    (prepend_row 1 [0, 0, 2, 4, 5] 0 (r175 P)
    (prepend_row 1 [0, 0, 2, 5, 4] 0 (r175 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 2, 5, 5] 0) t
  exact u

private theorem r293 : Row P [0, 0, 0, 1, 2, 5] 4
    ⟨13, 1662, 56330,
    -5469, 411624, -81120,
    0, 792, -183360,
    14100, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 2, 5] 4 (r179 P)
    (prepend_row 4 [2, 0, 0, 0, 2, 5] 3 (r263 P)
    (prepend_row (-6) [3, 0, 0, 0, 2, 5] 2 (r279 P)
    (prepend_row 4 [4, 0, 0, 0, 2, 5] 1 (r288 P)
    (prepend_row (-1) [5, 0, 0, 0, 2, 5] 0 (r292 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 5] 4) t
  exact u

private theorem r294 : Row P [0, 0, 0, 0, 2, 5] 5
    ⟨246, 14520, 361330,
    -58090, 2052395, -593010,
    36, 13290, -1075480,
    123590, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 5] 5 (r220 P)
    (prepend_row 1 [0, 0, 0, 2, 4] 5 (r177 P)
    (prepend_row 5 [1, 0, 0, 0, 2, 5] 4 (r293 P)
    (prepend_row (-10) [2, 0, 0, 0, 2, 5] 3 (r263 P)
    (prepend_row 10 [3, 0, 0, 0, 2, 5] 2 (r279 P)
    (prepend_row (-5) [4, 0, 0, 0, 2, 5] 1 (r288 P)
    (prepend_row 1 [5, 0, 0, 0, 2, 5] 0 (r292 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 5] 5) t
  exact u

private theorem r295 : Row P [0, 0, 0, 1, 2, 6] 3
    ⟨0, 12, 1197,
    -33, 26808, -1544,
    117720, 0, -10470,
    210, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 2, 6] 3 (r181 P)
    (prepend_row 3 [2, 0, 0, 0, 2, 6] 2 (r265 P)
    (prepend_row (-3) [3, 0, 0, 0, 2, 6] 1 (r281 P)
    (prepend_row 1 [4, 0, 0, 0, 2, 6] 0 (r289 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 6] 3) t
  exact u

private theorem r296 : Row P [0, 0, 0, 0, 2, 6] 4
    ⟨1, 180, 9520,
    -641, 147135, -15206,
    506904, 102, -72720,
    2910, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 6] 4 (r222 P)
    (prepend_row 1 [0, 0, 0, 2, 5] 4 (r179 P)
    (prepend_row 4 [1, 0, 0, 0, 2, 6] 3 (r295 P)
    (prepend_row (-6) [2, 0, 0, 0, 2, 6] 2 (r265 P)
    (prepend_row 4 [3, 0, 0, 0, 2, 6] 1 (r281 P)
    (prepend_row (-1) [4, 0, 0, 0, 2, 6] 0 (r289 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 6] 4) t
  exact u

private theorem r297 : Row P [0, 0, 0, 1, 2, 7] 2
    ⟨0, 0, 11,
    0, 762, -10,
    10280, 0, -210,
    0, 19690⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 2, 7] 2 (r183 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 7] 1 (r267 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 7] 0 (r282 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 7] 2) t
  exact u

private theorem r298 : Row P [0, 0, 0, 0, 2, 7] 3
    ⟨0, 1, 140,
    -3, 4980, -199,
    46675, 0, -2160,
    30, 71045⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 7] 3 (r224 P)
    (prepend_row 1 [0, 0, 0, 2, 6] 3 (r181 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 7] 2 (r297 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 7] 1 (r267 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 7] 0 (r282 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 7] 3) t
  exact u

private theorem r299 : Row P [0, 0, 0, 1, 2, 8] 1
    ⟨0, 0, 0,
    0, 10, 0,
    420, 0, 0,
    0, 2460⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 2, 8] 1 (r185 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 8] 0 (r268 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 8] 1) t
  exact u

private theorem r300 : Row P [0, 0, 0, 0, 2, 8] 2
    ⟨0, 0, 1,
    0, 98, -1,
    2120, 0, -30,
    0, 8770⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 8] 2 (r226 P)
    (prepend_row 1 [0, 0, 0, 2, 7] 2 (r183 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 8] 1 (r299 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 8] 0 (r268 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 8] 2) t
  exact u

private theorem r301 : Row P [0, 0, 0, 1, 2, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    9, 0, 0,
    0, 162⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 2, 9] 0 (r186 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 9] 0) t
  exact u

private theorem r302 : Row P [0, 0, 0, 0, 2, 9] 1
    ⟨0, 0, 0,
    0, 1, 0,
    60, 0, 0,
    0, 570⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 9] 1 (r228 P)
    (prepend_row 1 [0, 0, 0, 2, 8] 1 (r185 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 9] 0 (r301 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 2, 9] 1) t
  exact u

private theorem r303 : Row P [0, 0, 0, 0, 2, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 26⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 10] 0 (r230 P)
    (prepend_row 1 [0, 0, 0, 2, 9] 0 (r186 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 2, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r304 : Row P [0, 0, 0, 0, 1, 2] 9
    ⟨958551804, -9183357792, 8070484140,
    16165303308, -3754900377, -13117268028,
    865448554, -2716375536, 1810116720,
    1219993740, -74835310⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 2] 9 (r188 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 2] 8 (r270 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 2] 7 (r284 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 2] 6 (r291 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 2] 5 (r294 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 2] 4 (r296 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 2] 3 (r298 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 2] 2 (r300 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 2] 1 (r302 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 2] 0 (r303 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r305 : Row P [0, 0, 0, 0, 0, 2] 10
    ⟨7666341480, -77699838600, 71439959325,
    147141583950, -34967917700, -127012485105,
    8572190581, -27579752550, 18939724620,
    12812145540, -804245635⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1] 10 (r233 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 2] 9 (r304 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 2] 8 (r270 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 2] 7 (r284 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 2] 6 (r291 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 2] 5 (r294 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 2] 4 (r296 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 2] 3 (r298 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 2] 2 (r300 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 2] 1 (r302 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 2] 0 (r303 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2] 10) t
  exact u

private theorem r306 : Row P [0, 0, 3, 3, 3, 3] 0
    ⟨0, 0, 0,
    12, 0, 0,
    0, 28, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 2, 3, 3, 3] 0 (r163 P)
    (prepend_row 1 [0, 3, 2, 3, 3] 0 (r163 P)
    (prepend_row 1 [0, 3, 3, 2, 3] 0 (r163 P)
    (prepend_row 1 [0, 3, 3, 3, 2] 0 (r163 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 3, 3, 3, 3] 0) t
  exact u

private theorem r307 : Row P [0, 0, 1, 3, 3, 3] 2
    ⟨0, 66, 0,
    1266, 0, 0,
    0, 1106, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 3, 3, 3] 2 (r190 P)
    (prepend_row 2 [2, 0, 0, 3, 3, 3] 1 (r272 P)
    (prepend_row (-1) [3, 0, 0, 3, 3, 3] 0 (r306 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 3, 3, 3] 2) t
  exact u

private theorem r308 : Row P [0, 0, 0, 3, 3, 3] 3
    ⟨6, 636, 6,
    5193, 0, 132,
    0, 1879, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 3, 3] 3 (r165 P)
    (prepend_row 1 [0, 0, 3, 2, 3] 3 (r165 P)
    (prepend_row 1 [0, 0, 3, 3, 2] 3 (r165 P)
    (prepend_row 3 [1, 0, 0, 3, 3, 3] 2 (r307 P)
    (prepend_row (-3) [2, 0, 0, 3, 3, 3] 1 (r272 P)
    (prepend_row 1 [3, 0, 0, 3, 3, 3] 0 (r306 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 3, 3, 3] 3) t
  exact u

private theorem r309 : Row P [0, 0, 1, 3, 3, 4] 1
    ⟨0, 0, 20,
    50, 0, 440,
    0, 150, 0,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 3, 3, 4] 1 (r192 P)
    (prepend_row 1 [2, 0, 0, 3, 3, 4] 0 (r273 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 3, 3, 4] 1) t
  exact u

private theorem r310 : Row P [0, 0, 0, 3, 3, 4] 2
    ⟨0, 12, 152,
    301, 0, 1504,
    0, 353, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 3, 4] 2 (r167 P)
    (prepend_row 1 [0, 0, 3, 2, 4] 2 (r167 P)
    (prepend_row 1 [0, 0, 3, 3, 3] 2 (r190 P)
    (prepend_row 2 [1, 0, 0, 3, 3, 4] 1 (r309 P)
    (prepend_row (-1) [2, 0, 0, 3, 3, 4] 0 (r273 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 3, 3, 4] 2) t
  exact u

private theorem r311 : Row P [0, 0, 1, 3, 3, 5] 0
    ⟨0, 0, 0,
    0, 18, 36,
    0, 9, 108,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 3, 3, 5] 0 (r193 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 3, 3, 5] 0) t
  exact u

private theorem r312 : Row P [0, 0, 0, 3, 3, 5] 1
    ⟨0, 0, 6,
    7, 92, 140,
    0, 24, 300,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 3, 5] 1 (r169 P)
    (prepend_row 1 [0, 0, 3, 2, 5] 1 (r169 P)
    (prepend_row 1 [0, 0, 3, 3, 4] 1 (r192 P)
    (prepend_row 1 [1, 0, 0, 3, 3, 5] 0 (r311 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 3, 3, 5] 1) t
  exact u

private theorem r313 : Row P [0, 0, 0, 3, 3, 6] 0
    ⟨0, 0, 0,
    0, 6, 6,
    38, 1, 38,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 3, 6] 0 (r170 P)
    (prepend_row 1 [0, 0, 3, 2, 6] 0 (r170 P)
    (prepend_row 1 [0, 0, 3, 3, 5] 0 (r193 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 3, 3, 6] 0) t
  exact u

private theorem r314 : Row P [0, 0, 0, 1, 3, 3] 5
    ⟨4708, 139680, 17970,
    39785, -5000, 174160,
    380, -357640, -16120,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 3, 3] 5 (r195 P)
    (prepend_row 5 [2, 0, 0, 0, 3, 3] 4 (r275 P)
    (prepend_row (-10) [3, 0, 0, 0, 3, 3] 3 (r308 P)
    (prepend_row 10 [4, 0, 0, 0, 3, 3] 2 (r310 P)
    (prepend_row (-5) [5, 0, 0, 0, 3, 3] 1 (r312 P)
    (prepend_row 1 [6, 0, 0, 0, 3, 3] 0 (r313 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 3] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r315 : Row P [0, 0, 0, 0, 3, 3] 6
    ⟨50120, 804100, 239912,
    -966606, -79884, 1369248,
    9680, -1498412, -163940,
    3000, -220⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3] 6 (r172 P)
    (prepend_row 1 [0, 0, 0, 3, 2] 6 (r172 P)
    (prepend_row 6 [1, 0, 0, 0, 3, 3] 5 (r314 P)
    (prepend_row (-15) [2, 0, 0, 0, 3, 3] 4 (r275 P)
    (prepend_row 20 [3, 0, 0, 0, 3, 3] 3 (r308 P)
    (prepend_row (-15) [4, 0, 0, 0, 3, 3] 2 (r310 P)
    (prepend_row 6 [5, 0, 0, 0, 3, 3] 1 (r312 P)
    (prepend_row (-1) [6, 0, 0, 0, 3, 3] 0 (r313 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 3, 3] 6) t
  exact u

private theorem r316 : Row P [0, 0, 1, 3, 4, 4] 0
    ⟨0, 0, 0,
    0, 0, 54,
    0, 18, 0,
    54, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 3, 4, 4] 0 (r196 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 3, 4, 4] 0) t
  exact u

private theorem r317 : Row P [0, 0, 0, 3, 4, 4] 1
    ⟨0, 0, 6,
    12, 0, 202,
    0, 48, 0,
    150, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 4, 4] 1 (r174 P)
    (prepend_row 1 [0, 0, 3, 3, 4] 1 (r192 P)
    (prepend_row 1 [0, 0, 3, 4, 3] 1 (r192 P)
    (prepend_row 1 [1, 0, 0, 3, 4, 4] 0 (r316 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 3, 4, 4] 1) t
  exact u

private theorem r318 : Row P [0, 0, 0, 3, 4, 5] 0
    ⟨0, 0, 0,
    0, 3, 13,
    0, 3, 25,
    19, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 4, 5] 0 (r175 P)
    (prepend_row 1 [0, 0, 3, 3, 5] 0 (r193 P)
    (prepend_row 1 [0, 0, 3, 4, 4] 0 (r196 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 3, 4, 5] 0) t
  exact u

private theorem r319 : Row P [0, 0, 0, 1, 3, 4] 4
    ⟨39, 4297, 43634,
    19455, -30, 111538,
    0, -26181, -250,
    6410, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 3, 4] 4 (r198 P)
    (prepend_row 4 [2, 0, 0, 0, 3, 4] 3 (r277 P)
    (prepend_row (-6) [3, 0, 0, 0, 3, 4] 2 (r310 P)
    (prepend_row 4 [4, 0, 0, 0, 3, 4] 1 (r317 P)
    (prepend_row (-1) [5, 0, 0, 0, 3, 4] 0 (r318 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 4] 4) t
  exact u

private theorem r320 : Row P [0, 0, 0, 0, 3, 4] 5
    ⟨675, 33615, 261180,
    51825, -873, 347863,
    65, -135811, -4295,
    55490, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 4] 5 (r177 P)
    (prepend_row 1 [0, 0, 0, 3, 3] 5 (r195 P)
    (prepend_row 5 [1, 0, 0, 0, 3, 4] 4 (r319 P)
    (prepend_row (-10) [2, 0, 0, 0, 3, 4] 3 (r277 P)
    (prepend_row 10 [3, 0, 0, 0, 3, 4] 2 (r310 P)
    (prepend_row (-5) [4, 0, 0, 0, 3, 4] 1 (r317 P)
    (prepend_row 1 [5, 0, 0, 0, 3, 4] 0 (r318 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 3, 4] 5) t
  exact u

private theorem r321 : Row P [0, 0, 0, 1, 3, 5] 3
    ⟨0, 48, 2046,
    741, 19386, 10846,
    0, -762, 24910,
    190, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 3, 5] 3 (r200 P)
    (prepend_row 3 [2, 0, 0, 0, 3, 5] 2 (r279 P)
    (prepend_row (-3) [3, 0, 0, 0, 3, 5] 1 (r312 P)
    (prepend_row 1 [4, 0, 0, 0, 3, 5] 0 (r318 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 5] 3) t
  exact u

private theorem r322 : Row P [0, 0, 0, 0, 3, 5] 4
    ⟨4, 619, 14664,
    3460, 98140, 38432,
    0, -4887, 70208,
    2600, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 5] 4 (r179 P)
    (prepend_row 1 [0, 0, 0, 3, 4] 4 (r198 P)
    (prepend_row 4 [1, 0, 0, 0, 3, 5] 3 (r321 P)
    (prepend_row (-6) [2, 0, 0, 0, 3, 5] 2 (r279 P)
    (prepend_row 4 [3, 0, 0, 0, 3, 5] 1 (r312 P)
    (prepend_row (-1) [4, 0, 0, 0, 3, 5] 0 (r318 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 3, 5] 4) t
  exact u

private theorem r323 : Row P [0, 0, 0, 1, 3, 6] 2
    ⟨0, 0, 33,
    11, 1238, 468,
    6550, -10, 3250,
    0, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 3, 6] 2 (r202 P)
    (prepend_row 2 [2, 0, 0, 0, 3, 6] 1 (r281 P)
    (prepend_row (-1) [3, 0, 0, 0, 3, 6] 0 (r313 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 6] 2) t
  exact u

private theorem r324 : Row P [0, 0, 0, 0, 3, 6] 3
    ⟨0, 5, 358,
    87, 7164, 1997,
    27455, -98, 9855,
    40, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 6] 3 (r181 P)
    (prepend_row 1 [0, 0, 0, 3, 5] 3 (r200 P)
    (prepend_row 3 [1, 0, 0, 0, 3, 6] 2 (r323 P)
    (prepend_row (-3) [2, 0, 0, 0, 3, 6] 1 (r281 P)
    (prepend_row 1 [3, 0, 0, 0, 3, 6] 0 (r313 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 3, 6] 3) t
  exact u

private theorem r325 : Row P [0, 0, 0, 1, 3, 7] 1
    ⟨0, 0, 0,
    0, 30, 10,
    610, 0, 210,
    0, 1100⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 3, 7] 1 (r204 P)
    (prepend_row 1 [2, 0, 0, 0, 3, 7] 0 (r282 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 7] 1) t
  exact u

private theorem r326 : Row P [0, 0, 0, 0, 3, 7] 2
    ⟨0, 0, 4,
    1, 238, 60,
    2680, -1, 670,
    0, 3870⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 7] 2 (r183 P)
    (prepend_row 1 [0, 0, 0, 3, 6] 2 (r202 P)
    (prepend_row 2 [1, 0, 0, 0, 3, 7] 1 (r325 P)
    (prepend_row (-1) [2, 0, 0, 0, 3, 7] 0 (r282 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 3, 7] 2) t
  exact u

private theorem r327 : Row P [0, 0, 0, 1, 3, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    27, 0, 9,
    0, 144⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 3, 8] 0 (r205 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 8] 0) t
  exact u

private theorem r328 : Row P [0, 0, 0, 0, 3, 8] 1
    ⟨0, 0, 0,
    0, 4, 1,
    130, 0, 30,
    0, 500⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 8] 1 (r185 P)
    (prepend_row 1 [0, 0, 0, 3, 7] 1 (r204 P)
    (prepend_row 1 [1, 0, 0, 0, 3, 8] 0 (r327 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 3, 8] 1) t
  exact u

private theorem r329 : Row P [0, 0, 0, 0, 3, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    4, 0, 1,
    0, 34⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 9] 0 (r186 P)
    (prepend_row 1 [0, 0, 0, 3, 8] 0 (r205 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 3, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r330 : Row P [0, 0, 0, 0, 1, 3] 8
    ⟨26604200, -21108780, 209207936,
    -673546888, -93185160, 251490432,
    19361920, 367019058, -66015910,
    19291440, -1262820⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 3] 8 (r207 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 3] 7 (r284 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 3] 6 (r315 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 3] 5 (r320 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 3] 4 (r322 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 3] 3 (r324 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 3] 2 (r326 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 3] 1 (r328 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 3] 0 (r329 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r331 : Row P [0, 0, 0, 0, 0, 3] 9
    ⟨227777424, -730340100, 1986877800,
    -3547153350, -936237375, 849751785,
    210400769, 2463522270, -353898761,
    237533100, -15893490⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2] 9 (r188 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 3] 8 (r330 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 3] 7 (r284 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 3] 6 (r315 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 3] 5 (r320 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 3] 4 (r322 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 3] 3 (r324 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 3] 2 (r326 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 3] 1 (r328 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 3] 0 (r329 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3] 9) t
  exact u

private theorem r332 : Row P [0, 0, 0, 4, 4, 4] 0
    ⟨0, 0, 0,
    0, 0, 18,
    0, 6, 0,
    18, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 3, 4, 4] 0 (r196 P)
    (prepend_row 1 [0, 0, 4, 3, 4] 0 (r196 P)
    (prepend_row 1 [0, 0, 4, 4, 3] 0 (r196 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 4, 4, 4] 0) t
  exact u

private theorem r333 : Row P [0, 0, 0, 1, 4, 4] 3
    ⟨0, 72, 1938,
    1548, 0, 24186,
    0, -1524, 0,
    29790, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 4, 4] 3 (r209 P)
    (prepend_row 3 [2, 0, 0, 0, 4, 4] 2 (r286 P)
    (prepend_row (-3) [3, 0, 0, 0, 4, 4] 1 (r317 P)
    (prepend_row 1 [4, 0, 0, 0, 4, 4] 0 (r332 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 4, 4] 3) t
  exact u

private theorem r334 : Row P [0, 0, 0, 0, 4, 4] 4
    ⟨6, 902, 13324,
    8070, -6, 99424,
    0, -9918, -50,
    104524, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 3, 4] 4 (r198 P)
    (prepend_row 1 [0, 0, 0, 4, 3] 4 (r198 P)
    (prepend_row 4 [1, 0, 0, 0, 4, 4] 3 (r333 P)
    (prepend_row (-6) [2, 0, 0, 0, 4, 4] 2 (r286 P)
    (prepend_row 4 [3, 0, 0, 0, 4, 4] 1 (r317 P)
    (prepend_row (-1) [4, 0, 0, 0, 4, 4] 0 (r332 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 4, 4] 4) t
  exact u

private theorem r335 : Row P [0, 0, 0, 1, 4, 5] 2
    ⟨0, 0, 44,
    33, 575, 1454,
    0, -30, 3380,
    3440, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 4, 5] 2 (r211 P)
    (prepend_row 2 [2, 0, 0, 0, 4, 5] 1 (r288 P)
    (prepend_row (-1) [3, 0, 0, 0, 4, 5] 0 (r318 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 4, 5] 2) t
  exact u

private theorem r336 : Row P [0, 0, 0, 0, 4, 5] 3
    ⟨0, 10, 449,
    276, 3156, 6782,
    0, -294, 11180,
    11816, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 3, 5] 3 (r200 P)
    (prepend_row 1 [0, 0, 0, 4, 4] 3 (r209 P)
    (prepend_row 3 [1, 0, 0, 0, 4, 5] 2 (r335 P)
    (prepend_row (-3) [2, 0, 0, 0, 4, 5] 1 (r288 P)
    (prepend_row 1 [3, 0, 0, 0, 4, 5] 0 (r318 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 4, 5] 3) t
  exact u

private theorem r337 : Row P [0, 0, 0, 1, 4, 6] 1
    ⟨0, 0, 0,
    0, 30, 40,
    270, 0, 420,
    210, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 4, 6] 1 (r213 P)
    (prepend_row 1 [2, 0, 0, 0, 4, 6] 0 (r289 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 4, 6] 1) t
  exact u

private theorem r338 : Row P [0, 0, 0, 0, 4, 6] 2
    ⟨0, 0, 7,
    4, 221, 249,
    1105, -4, 1395,
    710, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 3, 6] 2 (r202 P)
    (prepend_row 1 [0, 0, 0, 4, 5] 2 (r211 P)
    (prepend_row 2 [1, 0, 0, 0, 4, 6] 1 (r337 P)
    (prepend_row (-1) [2, 0, 0, 0, 4, 6] 0 (r289 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 4, 6] 2) t
  exact u

private theorem r339 : Row P [0, 0, 0, 1, 4, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    27, 0, 27,
    9, 45⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 4, 7] 0 (r214 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 4, 7] 0) t
  exact u

private theorem r340 : Row P [0, 0, 0, 0, 4, 7] 1
    ⟨0, 0, 0,
    0, 6, 5,
    115, 0, 90,
    30, 155⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 3, 7] 1 (r204 P)
    (prepend_row 1 [0, 0, 0, 4, 6] 1 (r213 P)
    (prepend_row 1 [1, 0, 0, 0, 4, 7] 0 (r339 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 4, 7] 1) t
  exact u

private theorem r341 : Row P [0, 0, 0, 0, 4, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    6, 0, 4,
    1, 21⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 3, 8] 0 (r205 P)
    (prepend_row 1 [0, 0, 0, 4, 7] 0 (r214 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 4, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r342 : Row P [0, 0, 0, 0, 1, 4] 7
    ⟨401835, 6608385, 84823809,
    -45224907, -1398663, -166955124,
    271030, 20135871, -4828945,
    46508150, -11725⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 4] 7 (r216 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 4] 6 (r291 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 4] 5 (r320 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 4] 4 (r334 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 4] 3 (r336 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 4] 2 (r338 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 4] 1 (r340 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 4] 0 (r341 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 4] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r343 : Row P [0, 0, 0, 0, 0, 4] 8
    ⟨3948840, 36622670, 526839600,
    -322535500, -16110000, -1034757480,
    3411990, 157127460, -37500945,
    308130295, -192635⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3] 8 (r207 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 4] 7 (r342 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 4] 6 (r291 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 4] 5 (r320 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 4] 4 (r334 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 4] 3 (r336 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 4] 2 (r338 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 4] 1 (r340 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 4] 0 (r341 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 4] 8) t
  exact u

private theorem r344 : Row P [0, 0, 0, 1, 5, 5] 1
    ⟨0, 0, 0,
    0, 20, 60,
    0, 0, 420,
    420, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 5, 5] 1 (r218 P)
    (prepend_row 1 [2, 0, 0, 0, 5, 5] 0 (r292 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 5, 5] 1) t
  exact u

private theorem r345 : Row P [0, 0, 0, 0, 5, 5] 2
    ⟨0, 0, 8,
    6, 142, 376,
    0, -6, 1408,
    1420, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 4, 5] 2 (r211 P)
    (prepend_row 1 [0, 0, 0, 5, 4] 2 (r211 P)
    (prepend_row 2 [1, 0, 0, 0, 5, 5] 1 (r344 P)
    (prepend_row (-1) [2, 0, 0, 0, 5, 5] 0 (r292 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 5, 5] 2) t
  exact u

private theorem r346 : Row P [0, 0, 0, 1, 5, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    9, 0, 36,
    27, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 5, 6] 0 (r219 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 5, 6] 0) t
  exact u

private theorem r347 : Row P [0, 0, 0, 0, 5, 6] 1
    ⟨0, 0, 0,
    0, 5, 10,
    36, 0, 120,
    90, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 4, 6] 1 (r213 P)
    (prepend_row 1 [0, 0, 0, 5, 5] 1 (r218 P)
    (prepend_row 1 [1, 0, 0, 0, 5, 6] 0 (r346 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 5, 6] 1) t
  exact u

private theorem r348 : Row P [0, 0, 0, 0, 5, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    4, 0, 7,
    4, 5⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 4, 7] 0 (r214 P)
    (prepend_row 1 [0, 0, 0, 5, 6] 0 (r219 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 5, 7] 0) t
  exact u

private theorem r349 : Row P [0, 0, 0, 0, 1, 5] 6
    ⟨3450, 181760, 4588660,
    -1049220, 25230030, -10494020,
    2336, 460860, -19256670,
    2853060, -50⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 5] 6 (r221 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 5] 5 (r294 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 5] 4 (r322 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 5] 3 (r336 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 5] 2 (r345 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 5] 1 (r347 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 5] 0 (r348 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 5] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r350 : Row P [0, 0, 0, 0, 0, 5] 7
    ⟨43379, 1361500, 30044455,
    -8874145, 136731441, -70388850,
    37754, 4181310, -110479526,
    20300005, -1409⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 4] 7 (r216 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 5] 6 (r349 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 5] 5 (r294 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 5] 4 (r322 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 5] 3 (r336 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 5] 2 (r345 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 5] 1 (r347 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 5] 0 (r348 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 5] 7) t
  exact u

private theorem r351 : Row P [0, 0, 0, 0, 6, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    2, 0, 8,
    6, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 5, 6] 0 (r219 P)
    (prepend_row 1 [0, 0, 0, 6, 5] 0 (r219 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 6, 6] 0) t
  exact u

private theorem r352 : Row P [0, 0, 0, 0, 1, 6] 5
    ⟨14, 2290, 117260,
    -12720, 1744285, -289220,
    5902990, 5680, -1386970,
    80710, 0⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 6] 5 (r223 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 6] 4 (r296 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 6] 3 (r324 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 6] 2 (r338 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 6] 1 (r347 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 6] 0 (r351 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 6] 5) t
  exact u

private theorem r353 : Row P [0, 0, 0, 0, 0, 6] 6
    ⟨295, 22665, 860235,
    -137715, 9990540, -2192025,
    28347331, 65495, -8382340,
    646290, -5⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 5] 6 (r221 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 6] 5 (r352 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 6] 4 (r296 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 6] 3 (r324 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 6] 2 (r338 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 6] 1 (r347 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 6] 0 (r351 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 6] 6) t
  exact u

private theorem r354 : Row P [0, 0, 0, 0, 1, 7] 4
    ⟨0, 13, 1688,
    -72, 57072, -4412,
    521860, 33, -47470,
    1280, 800630⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 7] 4 (r225 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 7] 3 (r298 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 7] 2 (r326 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 7] 1 (r340 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 7] 0 (r348 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 7] 4) t
  exact u

private theorem r355 : Row P [0, 0, 0, 0, 0, 7] 5
    ⟨1, 215, 15210,
    -1285, 357695, -41235,
    2572351, 625, -313735,
    12610, 3330630⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 6] 5 (r223 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 7] 4 (r354 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 7] 3 (r298 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 7] 2 (r326 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 7] 1 (r340 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 7] 0 (r348 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 7] 5) t
  exact u

private theorem r356 : Row P [0, 0, 0, 0, 1, 8] 3
    ⟨0, 0, 12,
    0, 1092, -33,
    22770, 0, -950,
    10, 94950⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 8] 3 (r227 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 8] 2 (r300 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 8] 1 (r328 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 8] 0 (r341 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 8] 3) t
  exact u

private theorem r357 : Row P [0, 0, 0, 0, 0, 8] 4
    ⟨0, 1, 170,
    -6, 8080, -486,
    117850, 3, -7411,
    155, 389054⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 7] 4 (r225 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 8] 3 (r356 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 8] 2 (r300 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 8] 1 (r328 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 8] 0 (r341 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 8] 4) t
  exact u

private theorem r358 : Row P [0, 0, 0, 0, 1, 9] 2
    ⟨0, 0, 0,
    0, 11, 0,
    620, 0, -10,
    0, 5930⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 9] 2 (r229 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 9] 1 (r302 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 9] 0 (r329 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 9] 2) t
  exact u

private theorem r359 : Row P [0, 0, 0, 0, 0, 9] 3
    ⟨0, 0, 1,
    0, 120, -3,
    3550, 0, -115,
    1, 23905⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 8] 3 (r227 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 9] 2 (r358 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 9] 1 (r302 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 9] 0 (r329 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 9] 3) t
  exact u

private theorem r360 : Row P [0, 0, 0, 0, 1, 10] 1
    ⟨0, 0, 0,
    0, 0, 0,
    10, 0, 0,
    0, 260⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 10] 1 (r231 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 10] 0 (r303 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 10] 1) t
  exact u

private theorem r361 : Row P [0, 0, 0, 0, 0, 10] 2
    ⟨0, 0, 0,
    0, 1, 0,
    75, 0, -1,
    0, 1030⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 9] 2 (r229 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 10] 1 (r360 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 10] 0 (r303 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 10] 2) t
  exact u

private theorem r362 : Row P [0, 0, 0, 0, 1, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 9⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 11] 0 (r232 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 11] 0) t
  exact u

private theorem r363 : Row P [0, 0, 0, 0, 0, 11] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 35⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 10] 1 (r231 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 11] 0 (r362 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 11] 1) t
  exact u

private theorem r364 : Row P [0, 0, 0, 0, 0, 12] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 11] 0 (r232 P)
    (done_row P))
  have u := assemble (string_row P [0, 0, 0, 0, 12] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r365 : Row P [0, 0, 0, 0, 0, 1] 11
    ⟨122489468640, -1429089527250, 1400619921525,
    3285515813250, -743038935045, -3159071342460,
    202734947206, -824986430400, 545635328920,
    370297864035, -22146395140⟩ := by
  have t := (prepend_row 9 [0, 0, 0, 0, 0] 11 (r234 P)
    (prepend_row 11 [2, 0, 0, 0, 0, 0] 10 (r305 P)
    (prepend_row (-55) [3, 0, 0, 0, 0, 0] 9 (r331 P)
    (prepend_row 165 [4, 0, 0, 0, 0, 0] 8 (r343 P)
    (prepend_row (-330) [5, 0, 0, 0, 0, 0] 7 (r350 P)
    (prepend_row 462 [6, 0, 0, 0, 0, 0] 6 (r353 P)
    (prepend_row (-462) [7, 0, 0, 0, 0, 0] 5 (r355 P)
    (prepend_row 330 [8, 0, 0, 0, 0, 0] 4 (r357 P)
    (prepend_row (-165) [9, 0, 0, 0, 0, 0] 3 (r359 P)
    (prepend_row 55 [10, 0, 0, 0, 0, 0] 2 (r361 P)
    (prepend_row (-11) [11, 0, 0, 0, 0, 0] 1 (r363 P)
    (prepend_row 1 [12, 0, 0, 0, 0, 0] 0 (r364 P)
    (done_row P)))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0] 11) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r366 : Row P [0, 0, 0, 0, 0, 0] 12
    ⟨1012085527860, -12198630487725, 12291741570460,
    29087224464870, -6707243061354, -28880636703600,
    1887470731884, -7612125116145, 5158308025134,
    3513195891370, -213628385784⟩ := by
  have t := (prepend_row 12 [1, 0, 0, 0, 0, 0] 11 (r365 P)
    (prepend_row (-66) [2, 0, 0, 0, 0, 0] 10 (r305 P)
    (prepend_row 220 [3, 0, 0, 0, 0, 0] 9 (r331 P)
    (prepend_row (-495) [4, 0, 0, 0, 0, 0] 8 (r343 P)
    (prepend_row 792 [5, 0, 0, 0, 0, 0] 7 (r350 P)
    (prepend_row (-924) [6, 0, 0, 0, 0, 0] 6 (r353 P)
    (prepend_row 792 [7, 0, 0, 0, 0, 0] 5 (r355 P)
    (prepend_row (-495) [8, 0, 0, 0, 0, 0] 4 (r357 P)
    (prepend_row 220 [9, 0, 0, 0, 0, 0] 3 (r359 P)
    (prepend_row (-66) [10, 0, 0, 0, 0, 0] 2 (r361 P)
    (prepend_row 12 [11, 0, 0, 0, 0, 0] 1 (r363 P)
    (prepend_row (-1) [12, 0, 0, 0, 0, 0] 0 (r364 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0] 12) t
  exact u

private theorem r367 : Row P [1, 2, 2, 2, 2, 2, 2] 0
    ⟨10, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [2, 2, 2, 2, 2, 2] 0 (top0 P)
    (done_row P))
  have u := assemble (dilaton_row P [2, 2, 2, 2, 2, 2] 0) t
  exact u

private theorem r368 : Row P [0, 2, 2, 2, 2, 2, 2] 1
    ⟨70, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 2, 2, 2] 1 (r235 P)
    (prepend_row 1 [2, 1, 2, 2, 2, 2] 1 (r235 P)
    (prepend_row 1 [2, 2, 1, 2, 2, 2] 1 (r235 P)
    (prepend_row 1 [2, 2, 2, 1, 2, 2] 1 (r235 P)
    (prepend_row 1 [2, 2, 2, 2, 1, 2] 1 (r235 P)
    (prepend_row 1 [2, 2, 2, 2, 2, 1] 1 (r235 P)
    (prepend_row 1 [1, 2, 2, 2, 2, 2, 2] 0 (r367 P)
    (done_row P))))))))
  have u := assemble (string_row P [2, 2, 2, 2, 2, 2] 1) t
  exact u

private theorem r369 : Row P [0, 2, 2, 2, 2, 2, 3] 0
    ⟨1, 45, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 2, 2, 3] 0 (r237 P)
    (prepend_row 1 [2, 1, 2, 2, 2, 3] 0 (r237 P)
    (prepend_row 1 [2, 2, 1, 2, 2, 3] 0 (r237 P)
    (prepend_row 1 [2, 2, 2, 1, 2, 3] 0 (r237 P)
    (prepend_row 1 [2, 2, 2, 2, 1, 3] 0 (r237 P)
    (prepend_row 1 [2, 2, 2, 2, 2, 2] 0 (top0 P)
    (done_row P)))))))
  have u := assemble (string_row P [2, 2, 2, 2, 2, 3] 0) t
  exact u

private theorem r370 : Row P [0, 1, 2, 2, 2, 2, 2] 2
    ⟨829, -495, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 2, 2, 2, 2, 2] 2 (r236 P)
    (prepend_row 2 [2, 0, 2, 2, 2, 2, 2] 1 (r368 P)
    (prepend_row (-1) [3, 0, 2, 2, 2, 2, 2] 0 (r369 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 2, 2] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r371 : Row P [0, 0, 2, 2, 2, 2, 2] 3
    ⟨6313, -8815, 1600,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 2] 3 (r240 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 2] 3 (r240 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 2] 3 (r240 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 2] 3 (r240 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 1] 3 (r240 P)
    (prepend_row 3 [1, 0, 2, 2, 2, 2, 2] 2 (r370 P)
    (prepend_row (-3) [2, 0, 2, 2, 2, 2, 2] 1 (r368 P)
    (prepend_row 1 [3, 0, 2, 2, 2, 2, 2] 0 (r369 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 2] 3) t
  exact u

private theorem r372 : Row P [0, 1, 2, 2, 2, 2, 3] 1
    ⟨11, 495, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 2, 2, 2, 2, 3] 1 (r238 P)
    (prepend_row 1 [2, 0, 2, 2, 2, 2, 3] 0 (r369 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 2, 3] 1) t
  exact u

private theorem r373 : Row P [0, 0, 2, 2, 2, 2, 3] 2
    ⟨134, 2800, 0,
    -960, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 3] 2 (r243 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 3] 2 (r243 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 3] 2 (r243 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 3] 2 (r243 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2] 2 (r236 P)
    (prepend_row 2 [1, 0, 2, 2, 2, 2, 3] 1 (r372 P)
    (prepend_row (-1) [2, 0, 2, 2, 2, 2, 3] 0 (r369 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 3] 2) t
  exact u

private theorem r374 : Row P [0, 1, 2, 2, 2, 2, 4] 0
    ⟨0, 10, 320,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 2, 2, 2, 2, 4] 0 (r239 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 2, 4] 0) t
  exact u

private theorem r375 : Row P [0, 0, 2, 2, 2, 2, 4] 1
    ⟨1, 95, 1600,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 4] 1 (r245 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 4] 1 (r245 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 4] 1 (r245 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 4] 1 (r245 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 3] 1 (r238 P)
    (prepend_row 1 [1, 0, 2, 2, 2, 2, 4] 0 (r374 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 4] 1) t
  exact u

private theorem r376 : Row P [0, 0, 2, 2, 2, 2, 5] 0
    ⟨0, 1, 68,
    0, 756, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 5] 0 (r247 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 5] 0 (r247 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 5] 0 (r247 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 5] 0 (r247 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 4] 0 (r239 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 5] 0) t
  exact u

private theorem r377 : Row P [0, 0, 1, 2, 2, 2, 2] 4
    ⟨83592, -220991, 76052,
    34560, -8316, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 2, 2] 4 (r241 P)
    (prepend_row 4 [2, 0, 0, 2, 2, 2, 2] 3 (r371 P)
    (prepend_row (-6) [3, 0, 0, 2, 2, 2, 2] 2 (r373 P)
    (prepend_row 4 [4, 0, 0, 2, 2, 2, 2] 1 (r375 P)
    (prepend_row (-1) [5, 0, 0, 2, 2, 2, 2] 0 (r376 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r378 : Row P [0, 0, 0, 2, 2, 2, 2] 5
    ⟨663685, -2367219, 1083448,
    831960, -205344, -166320,
    11520, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2] 5 (r250 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2] 5 (r250 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2] 5 (r250 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1] 5 (r250 P)
    (prepend_row 5 [1, 0, 0, 2, 2, 2, 2] 4 (r377 P)
    (prepend_row (-10) [2, 0, 0, 2, 2, 2, 2] 3 (r371 P)
    (prepend_row 10 [3, 0, 0, 2, 2, 2, 2] 2 (r373 P)
    (prepend_row (-5) [4, 0, 0, 2, 2, 2, 2] 1 (r375 P)
    (prepend_row 1 [5, 0, 0, 2, 2, 2, 2] 0 (r376 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2] 5) t
  exact u

private theorem r379 : Row P [0, 1, 2, 2, 2, 3, 3] 0
    ⟨0, 20, 0,
    240, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 2, 2, 2, 3, 3] 0 (r242 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 3, 3] 0) t
  exact u

private theorem r380 : Row P [0, 0, 2, 2, 2, 3, 3] 1
    ⟨2, 170, 0,
    960, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 3, 3] 1 (r252 P)
    (prepend_row 1 [0, 2, 1, 2, 3, 3] 1 (r252 P)
    (prepend_row 1 [0, 2, 2, 1, 3, 3] 1 (r252 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 3] 1 (r238 P)
    (prepend_row 1 [0, 2, 2, 2, 3, 2] 1 (r238 P)
    (prepend_row 1 [1, 0, 2, 2, 2, 3, 3] 0 (r379 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 2, 2, 3, 3] 1) t
  exact u

private theorem r381 : Row P [0, 0, 2, 2, 2, 3, 4] 0
    ⟨0, 3, 59,
    51, 0, 378,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 3, 4] 0 (r254 P)
    (prepend_row 1 [0, 2, 1, 2, 3, 4] 0 (r254 P)
    (prepend_row 1 [0, 2, 2, 1, 3, 4] 0 (r254 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 4] 0 (r239 P)
    (prepend_row 1 [0, 2, 2, 2, 3, 3] 0 (r242 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 2, 2, 3, 4] 0) t
  exact u

private theorem r382 : Row P [0, 0, 1, 2, 2, 2, 3] 3
    ⟨1696, 32523, 649,
    -33999, 0, 4158,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 2, 3] 3 (r244 P)
    (prepend_row 3 [2, 0, 0, 2, 2, 2, 3] 2 (r373 P)
    (prepend_row (-3) [3, 0, 0, 2, 2, 2, 3] 1 (r380 P)
    (prepend_row 1 [4, 0, 0, 2, 2, 2, 3] 0 (r381 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 3] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r383 : Row P [0, 0, 0, 2, 2, 2, 3] 4
    ⟨16774, 177138, 16597,
    -311751, -1866, 65250,
    0, 12474, -2880,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 3] 4 (r257 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 3] 4 (r257 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 3] 4 (r257 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2] 4 (r241 P)
    (prepend_row 4 [1, 0, 0, 2, 2, 2, 3] 3 (r382 P)
    (prepend_row (-6) [2, 0, 0, 2, 2, 2, 3] 2 (r373 P)
    (prepend_row 4 [3, 0, 0, 2, 2, 2, 3] 1 (r380 P)
    (prepend_row (-1) [4, 0, 0, 2, 2, 2, 3] 0 (r381 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 3] 4) t
  exact u

private theorem r384 : Row P [0, 0, 1, 2, 2, 2, 4] 2
    ⟨12, 1107, 18551,
    -561, 0, -4158,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 2, 4] 2 (r246 P)
    (prepend_row 2 [2, 0, 0, 2, 2, 2, 4] 1 (r375 P)
    (prepend_row (-1) [3, 0, 0, 2, 2, 2, 4] 0 (r381 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 4] 2) t
  exact u

private theorem r385 : Row P [0, 0, 0, 2, 2, 2, 4] 3
    ⟨199, 8625, 102790,
    -9450, 0, -47340,
    0, 0, 0,
    2880, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 4] 3 (r260 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 4] 3 (r260 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 4] 3 (r260 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3] 3 (r244 P)
    (prepend_row 3 [1, 0, 0, 2, 2, 2, 4] 2 (r384 P)
    (prepend_row (-3) [2, 0, 0, 2, 2, 2, 4] 1 (r375 P)
    (prepend_row 1 [3, 0, 0, 2, 2, 2, 4] 0 (r381 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 4] 3) t
  exact u

private theorem r386 : Row P [0, 0, 1, 2, 2, 2, 5] 1
    ⟨0, 11, 748,
    0, 8316, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 2, 5] 1 (r248 P)
    (prepend_row 1 [2, 0, 0, 2, 2, 2, 5] 0 (r376 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 5] 1) t
  exact u

private theorem r387 : Row P [0, 0, 0, 2, 2, 2, 5] 2
    ⟨1, 146, 5153,
    -81, 39714, -1278,
    0, 0, -2880,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 5] 2 (r262 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 5] 2 (r262 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 5] 2 (r262 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 4] 2 (r246 P)
    (prepend_row 2 [1, 0, 0, 2, 2, 2, 5] 1 (r386 P)
    (prepend_row (-1) [2, 0, 0, 2, 2, 2, 5] 0 (r376 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 5] 2) t
  exact u

private theorem r388 : Row P [0, 0, 1, 2, 2, 2, 6] 0
    ⟨0, 0, 10,
    0, 450, 0,
    2880, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 2, 6] 0 (r249 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 6] 0) t
  exact u

private theorem r389 : Row P [0, 0, 0, 2, 2, 2, 6] 1
    ⟨0, 1, 108,
    0, 2556, 0,
    11520, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 6] 1 (r264 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 6] 1 (r264 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 6] 1 (r264 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 5] 1 (r248 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 2, 6] 0 (r388 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 6] 1) t
  exact u

private theorem r390 : Row P [0, 0, 0, 2, 2, 2, 7] 0
    ⟨0, 0, 1,
    0, 72, 0,
    990, 0, 0,
    0, 1890⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 7] 0 (r266 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 7] 0 (r266 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 7] 0 (r266 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 6] 0 (r249 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 7] 0) t
  exact u

private theorem r391 : Row P [0, 0, 0, 1, 2, 2, 2] 6
    ⟨9552415, -48371208, 28004605,
    32450490, -7588980, -12436200,
    818550, -810810, 518400,
    345600, -20790⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 2, 2] 6 (r251 P)
    (prepend_row 6 [2, 0, 0, 0, 2, 2, 2] 5 (r378 P)
    (prepend_row (-15) [3, 0, 0, 0, 2, 2, 2] 4 (r383 P)
    (prepend_row 20 [4, 0, 0, 0, 2, 2, 2] 3 (r385 P)
    (prepend_row (-15) [5, 0, 0, 0, 2, 2, 2] 2 (r387 P)
    (prepend_row 6 [6, 0, 0, 0, 2, 2, 2] 1 (r389 P)
    (prepend_row (-1) [7, 0, 0, 0, 2, 2, 2] 0 (r390 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r392 : Row P [0, 0, 0, 0, 2, 2, 2] 7
    ⟨78090481, -459071977, 299887568,
    400004766, -95992557, -198606492,
    13453380, -20655810, 13744080,
    9194850, -572850⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2] 7 (r269 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2] 7 (r269 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1] 7 (r269 P)
    (prepend_row 7 [1, 0, 0, 0, 2, 2, 2] 6 (r391 P)
    (prepend_row (-21) [2, 0, 0, 0, 2, 2, 2] 5 (r378 P)
    (prepend_row 35 [3, 0, 0, 0, 2, 2, 2] 4 (r383 P)
    (prepend_row (-35) [4, 0, 0, 0, 2, 2, 2] 3 (r385 P)
    (prepend_row 21 [5, 0, 0, 0, 2, 2, 2] 2 (r387 P)
    (prepend_row (-7) [6, 0, 0, 0, 2, 2, 2] 1 (r389 P)
    (prepend_row 1 [7, 0, 0, 0, 2, 2, 2] 0 (r390 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2] 7) t
  exact u

private theorem r393 : Row P [0, 0, 2, 2, 3, 3, 3] 0
    ⟨0, 6, 0,
    126, 0, 0,
    0, 126, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 3, 3, 3] 0 (r271 P)
    (prepend_row 1 [0, 2, 1, 3, 3, 3] 0 (r271 P)
    (prepend_row 1 [0, 2, 2, 2, 3, 3] 0 (r242 P)
    (prepend_row 1 [0, 2, 2, 3, 2, 3] 0 (r242 P)
    (prepend_row 1 [0, 2, 2, 3, 3, 2] 0 (r242 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 2, 2, 3, 3, 3] 0) t
  exact u

private theorem r394 : Row P [0, 0, 1, 2, 2, 3, 3] 2
    ⟨24, 1974, 0,
    10134, 0, 0,
    0, -1386, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 3, 3] 2 (r253 P)
    (prepend_row 2 [2, 0, 0, 2, 2, 3, 3] 1 (r380 P)
    (prepend_row (-1) [3, 0, 0, 2, 2, 3, 3] 0 (r393 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 3, 3] 2) t
  exact u

private theorem r395 : Row P [0, 0, 0, 2, 2, 3, 3] 3
    ⟨374, 14028, 158,
    36814, 0, 1636,
    0, -12048, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 3, 3] 3 (r274 P)
    (prepend_row 1 [0, 0, 2, 1, 3, 3] 3 (r274 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3] 3 (r244 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 2] 3 (r244 P)
    (prepend_row 3 [1, 0, 0, 2, 2, 3, 3] 2 (r394 P)
    (prepend_row (-3) [2, 0, 0, 2, 2, 3, 3] 1 (r380 P)
    (prepend_row 1 [3, 0, 0, 2, 2, 3, 3] 0 (r393 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 3, 3] 3) t
  exact u

private theorem r396 : Row P [0, 0, 1, 2, 2, 3, 4] 1
    ⟨0, 33, 649,
    561, 0, 4158,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 3, 4] 1 (r255 P)
    (prepend_row 1 [2, 0, 0, 2, 2, 3, 4] 0 (r381 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 3, 4] 1) t
  exact u

private theorem r397 : Row P [0, 0, 0, 2, 2, 3, 4] 2
    ⟨3, 385, 4038,
    2876, 0, 14996,
    0, -426, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 3, 4] 2 (r276 P)
    (prepend_row 1 [0, 0, 2, 1, 3, 4] 2 (r276 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 4] 2 (r246 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 3] 2 (r253 P)
    (prepend_row 2 [1, 0, 0, 2, 2, 3, 4] 1 (r396 P)
    (prepend_row (-1) [2, 0, 0, 2, 2, 3, 4] 0 (r381 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 3, 4] 2) t
  exact u

private theorem r398 : Row P [0, 0, 1, 2, 2, 3, 5] 0
    ⟨0, 0, 20,
    10, 370, 300,
    0, 0, 960,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 3, 5] 0 (r256 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 3, 5] 0) t
  exact u

private theorem r399 : Row P [0, 0, 0, 2, 2, 3, 5] 1
    ⟨0, 4, 187,
    81, 1866, 1278,
    0, 0, 2880,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 3, 5] 1 (r278 P)
    (prepend_row 1 [0, 0, 2, 1, 3, 5] 1 (r278 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 5] 1 (r248 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 4] 1 (r255 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 3, 5] 0 (r398 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 2, 3, 5] 1) t
  exact u

private theorem r400 : Row P [0, 0, 0, 2, 2, 3, 6] 0
    ⟨0, 0, 3,
    1, 118, 48,
    630, 0, 330,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 3, 6] 0 (r280 P)
    (prepend_row 1 [0, 0, 2, 1, 3, 6] 0 (r280 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 6] 0 (r249 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 5] 0 (r256 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 2, 3, 6] 0) t
  exact u

private theorem r401 : Row P [0, 0, 0, 1, 2, 2, 3] 5
    ⟨233120, 1982440, 515333,
    -6319279, -110662, 1889688,
    6930, 759690, -169170,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 2, 3] 5 (r258 P)
    (prepend_row 5 [2, 0, 0, 0, 2, 2, 3] 4 (r383 P)
    (prepend_row (-10) [3, 0, 0, 0, 2, 2, 3] 3 (r395 P)
    (prepend_row 10 [4, 0, 0, 0, 2, 2, 3] 2 (r397 P)
    (prepend_row (-5) [5, 0, 0, 0, 2, 2, 3] 1 (r399 P)
    (prepend_row 1 [6, 0, 0, 0, 2, 2, 3] 0 (r400 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 3] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r402 : Row P [0, 0, 0, 0, 2, 2, 3] 6
    ⟨2153160, 8681005, 6654900,
    -45261257, -1831234, 15151264,
    191020, 8061750, -1806330,
    61800, -4090⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3] 6 (r283 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3] 6 (r283 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2] 6 (r251 P)
    (prepend_row 6 [1, 0, 0, 0, 2, 2, 3] 5 (r401 P)
    (prepend_row (-15) [2, 0, 0, 0, 2, 2, 3] 4 (r383 P)
    (prepend_row 20 [3, 0, 0, 0, 2, 2, 3] 3 (r395 P)
    (prepend_row (-15) [4, 0, 0, 0, 2, 2, 3] 2 (r397 P)
    (prepend_row 6 [5, 0, 0, 0, 2, 2, 3] 1 (r399 P)
    (prepend_row (-1) [6, 0, 0, 0, 2, 2, 3] 0 (r400 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3] 6) t
  exact u

private theorem r403 : Row P [0, 0, 1, 2, 2, 4, 4] 0
    ⟨0, 0, 20,
    20, 0, 600,
    0, 0, 0,
    960, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 2, 4, 4] 0 (r259 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 4, 4] 0) t
  exact u

private theorem r404 : Row P [0, 0, 0, 2, 2, 4, 4] 1
    ⟨0, 6, 178,
    162, 0, 2556,
    0, 0, 0,
    2880, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 4, 4] 1 (r285 P)
    (prepend_row 1 [0, 0, 2, 1, 4, 4] 1 (r285 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 4] 1 (r255 P)
    (prepend_row 1 [0, 0, 2, 2, 4, 3] 1 (r255 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 4, 4] 0 (r403 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 2, 4, 4] 1) t
  exact u

private theorem r405 : Row P [0, 0, 0, 2, 2, 4, 5] 0
    ⟨0, 0, 4,
    3, 55, 144,
    0, 0, 330,
    330, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 4, 5] 0 (r287 P)
    (prepend_row 1 [0, 0, 2, 1, 4, 5] 0 (r287 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 5] 0 (r256 P)
    (prepend_row 1 [0, 0, 2, 2, 4, 4] 0 (r259 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 2, 4, 5] 0) t
  exact u

private theorem r406 : Row P [0, 0, 0, 1, 2, 2, 4] 4
    ⟨2678, 107094, 1299700,
    -230361, -605, -1117296,
    0, 15336, -3630,
    134610, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 2, 4] 4 (r261 P)
    (prepend_row 4 [2, 0, 0, 0, 2, 2, 4] 3 (r385 P)
    (prepend_row (-6) [3, 0, 0, 0, 2, 2, 4] 2 (r397 P)
    (prepend_row 4 [4, 0, 0, 0, 2, 2, 4] 1 (r404 P)
    (prepend_row (-1) [5, 0, 0, 0, 2, 2, 4] 0 (r405 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 4] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r407 : Row P [0, 0, 0, 0, 2, 2, 4] 5
    ⟨31770, 753580, 7782022,
    -2150476, -18172, -8014258,
    1170, 273330, -67350,
    1252500, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 4] 5 (r290 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 4] 5 (r290 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3] 5 (r258 P)
    (prepend_row 5 [1, 0, 0, 0, 2, 2, 4] 4 (r406 P)
    (prepend_row (-10) [2, 0, 0, 0, 2, 2, 4] 3 (r385 P)
    (prepend_row 10 [3, 0, 0, 0, 2, 2, 4] 2 (r397 P)
    (prepend_row (-5) [4, 0, 0, 0, 2, 2, 4] 1 (r404 P)
    (prepend_row 1 [5, 0, 0, 0, 2, 2, 4] 0 (r405 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 4] 5) t
  exact u

private theorem r408 : Row P [0, 0, 0, 1, 2, 2, 5] 3
    ⟨13, 1806, 62732,
    -2883, 473969, -44424,
    0, 0, -100050,
    3630, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 2, 5] 3 (r263 P)
    (prepend_row 3 [2, 0, 0, 0, 2, 2, 5] 2 (r387 P)
    (prepend_row (-3) [3, 0, 0, 0, 2, 2, 5] 1 (r399 P)
    (prepend_row 1 [4, 0, 0, 0, 2, 2, 5] 0 (r405 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 5] 3) t
  exact u

private theorem r409 : Row P [0, 0, 0, 0, 2, 2, 5] 4
    ⟨262, 17176, 424620,
    -39258, 2488194, -412104,
    0, 2862, -738780,
    53580, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 5] 4 (r293 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 5] 4 (r293 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 4] 4 (r261 P)
    (prepend_row 4 [1, 0, 0, 0, 2, 2, 5] 3 (r408 P)
    (prepend_row (-6) [2, 0, 0, 0, 2, 2, 5] 2 (r387 P)
    (prepend_row 4 [3, 0, 0, 0, 2, 2, 5] 1 (r399 P)
    (prepend_row (-1) [4, 0, 0, 0, 2, 2, 5] 0 (r405 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 5] 4) t
  exact u

private theorem r410 : Row P [0, 0, 0, 1, 2, 2, 6] 2
    ⟨0, 12, 1263,
    -11, 29374, -528,
    131310, 0, -3630,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 2, 6] 2 (r265 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 2, 6] 1 (r389 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 2, 6] 0 (r400 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 6] 2) t
  exact u

private theorem r411 : Row P [0, 0, 0, 0, 2, 2, 6] 3
    ⟨1, 195, 10645,
    -338, 170225, -8314,
    595440, 0, -39810,
    750, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 6] 3 (r295 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 6] 3 (r295 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 5] 3 (r263 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 2, 6] 2 (r410 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 2, 6] 1 (r389 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 2, 6] 0 (r400 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 6] 3) t
  exact u

private theorem r412 : Row P [0, 0, 0, 1, 2, 2, 7] 1
    ⟨0, 0, 11,
    0, 792, 0,
    10890, 0, 0,
    0, 20790⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 2, 7] 1 (r267 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 7] 0 (r390 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 7] 1) t
  exact u

private theorem r413 : Row P [0, 0, 0, 0, 2, 2, 7] 2
    ⟨0, 1, 148,
    -1, 5474, -68,
    52240, 0, -750,
    0, 79070⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 7] 2 (r297 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 7] 2 (r297 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 6] 2 (r265 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 7] 1 (r412 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 7] 0 (r390 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 7] 2) t
  exact u

private theorem r414 : Row P [0, 0, 0, 1, 2, 2, 8] 0
    ⟨0, 0, 0,
    0, 10, 0,
    420, 0, 0,
    0, 2460⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 2, 8] 0 (r268 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 8] 0) t
  exact u

private theorem r415 : Row P [0, 0, 0, 0, 2, 2, 8] 1
    ⟨0, 0, 1,
    0, 102, 0,
    2250, 0, 0,
    0, 9270⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 8] 1 (r299 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 8] 1 (r299 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 7] 1 (r267 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 8] 0 (r414 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 8] 1) t
  exact u

private theorem r416 : Row P [0, 0, 0, 0, 2, 2, 9] 0
    ⟨0, 0, 0,
    0, 1, 0,
    60, 0, 0,
    0, 570⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 9] 0 (r301 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 9] 0 (r301 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 8] 0 (r268 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r417 : Row P [0, 0, 0, 0, 1, 2, 2] 8
    ⟨1202960164, -8920716784, 6641760200,
    11080013728, -2530463843, -7021808976,
    453242460, -1090352340, 700801920,
    470416800, -28012350⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 2] 8 (r270 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 2, 2] 7 (r392 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 2, 2] 6 (r402 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 2, 2] 5 (r407 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 2, 2] 4 (r409 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 2, 2] 3 (r411 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 2, 2] 2 (r413 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 2, 2] 1 (r415 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 2, 2] 0 (r416 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r418 : Row P [0, 0, 0, 0, 0, 2, 2] 9
    ⟨10109383116, -81490174296, 64751947719,
    114114654828, -26680367582, -80049709620,
    5293499318, -13859204940, 9199648980,
    6196788360, -378739070⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2] 9 (r304 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1] 9 (r304 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 2, 2] 8 (r417 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 2, 2] 7 (r392 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 2, 2] 6 (r402 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 2, 2] 5 (r407 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 2, 2] 4 (r409 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 2, 2] 3 (r411 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 2, 2] 2 (r413 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 2, 2] 1 (r415 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 2, 2] 0 (r416 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2] 9) t
  exact u

private theorem r419 : Row P [0, 0, 1, 2, 3, 3, 3] 1
    ⟨0, 66, 0,
    1386, 0, 0,
    0, 1386, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 3, 3, 3] 1 (r272 P)
    (prepend_row 1 [2, 0, 0, 2, 3, 3, 3] 0 (r393 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 3, 3, 3] 1) t
  exact u

private theorem r420 : Row P [0, 0, 0, 2, 3, 3, 3] 2
    ⟨6, 684, 0,
    6414, 0, 0,
    0, 3374, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 3, 3] 2 (r307 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 3] 2 (r253 P)
    (prepend_row 1 [0, 0, 2, 3, 2, 3] 2 (r253 P)
    (prepend_row 1 [0, 0, 2, 3, 3, 2] 2 (r253 P)
    (prepend_row 2 [1, 0, 0, 2, 3, 3, 3] 1 (r419 P)
    (prepend_row (-1) [2, 0, 0, 2, 3, 3, 3] 0 (r393 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 3, 3, 3] 2) t
  exact u

private theorem r421 : Row P [0, 0, 1, 2, 3, 3, 4] 0
    ⟨0, 0, 20,
    50, 0, 440,
    0, 150, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 2, 3, 3, 4] 0 (r273 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 3, 3, 4] 0) t
  exact u

private theorem r422 : Row P [0, 0, 0, 2, 3, 3, 4] 1
    ⟨0, 12, 158,
    328, 0, 1636,
    0, 426, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 3, 4] 1 (r309 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 4] 1 (r255 P)
    (prepend_row 1 [0, 0, 2, 3, 2, 4] 1 (r255 P)
    (prepend_row 1 [0, 0, 2, 3, 3, 3] 1 (r272 P)
    (prepend_row 1 [1, 0, 0, 2, 3, 3, 4] 0 (r421 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 3, 3, 4] 1) t
  exact u

private theorem r423 : Row P [0, 0, 0, 2, 3, 3, 5] 0
    ⟨0, 0, 6,
    7, 92, 140,
    0, 24, 300,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 3, 5] 0 (r311 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 5] 0 (r256 P)
    (prepend_row 1 [0, 0, 2, 3, 2, 5] 0 (r256 P)
    (prepend_row 1 [0, 0, 2, 3, 3, 4] 0 (r273 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 3, 3, 5] 0) t
  exact u

private theorem r424 : Row P [0, 0, 0, 1, 2, 3, 3] 4
    ⟨5020, 172176, 7518,
    295567, -1012, 76988,
    0, -275916, -3300,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 3, 3] 4 (r275 P)
    (prepend_row 4 [2, 0, 0, 0, 2, 3, 3] 3 (r395 P)
    (prepend_row (-6) [3, 0, 0, 0, 2, 3, 3] 2 (r420 P)
    (prepend_row 4 [4, 0, 0, 0, 2, 3, 3] 1 (r422 P)
    (prepend_row (-1) [5, 0, 0, 0, 2, 3, 3] 0 (r423 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 3] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r425 : Row P [0, 0, 0, 0, 2, 3, 3] 5
    ⟨56720, 1113700, 132092,
    327839, -28392, 821936,
    1640, -1468886, -60460,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 3] 5 (r314 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3] 5 (r258 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 2] 5 (r258 P)
    (prepend_row 5 [1, 0, 0, 0, 2, 3, 3] 4 (r424 P)
    (prepend_row (-10) [2, 0, 0, 0, 2, 3, 3] 3 (r395 P)
    (prepend_row 10 [3, 0, 0, 0, 2, 3, 3] 2 (r420 P)
    (prepend_row (-5) [4, 0, 0, 0, 2, 3, 3] 1 (r422 P)
    (prepend_row 1 [5, 0, 0, 0, 2, 3, 3] 0 (r423 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 3] 5) t
  exact u

private theorem r426 : Row P [0, 0, 0, 2, 3, 4, 4] 0
    ⟨0, 0, 6,
    12, 0, 202,
    0, 48, 0,
    150, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 4, 4] 0 (r316 P)
    (prepend_row 1 [0, 0, 2, 2, 4, 4] 0 (r259 P)
    (prepend_row 1 [0, 0, 2, 3, 3, 4] 0 (r273 P)
    (prepend_row 1 [0, 0, 2, 3, 4, 3] 0 (r273 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 2, 3, 4, 4] 0) t
  exact u

private theorem r427 : Row P [0, 0, 0, 1, 2, 3, 4] 3
    ⟨39, 4729, 48926,
    29976, 0, 159542,
    0, -14808, 0,
    1650, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 3, 4] 3 (r277 P)
    (prepend_row 3 [2, 0, 0, 0, 2, 3, 4] 2 (r397 P)
    (prepend_row (-3) [3, 0, 0, 0, 2, 3, 4] 1 (r422 P)
    (prepend_row 1 [4, 0, 0, 0, 2, 3, 4] 0 (r426 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 4] 3) t
  exact u

private theorem r428 : Row P [0, 0, 0, 0, 2, 3, 4] 4
    ⟨723, 40451, 307568,
    124357, -177, 587672,
    0, -100839, -880,
    24050, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 4] 4 (r319 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 4] 4 (r261 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3] 4 (r275 P)
    (prepend_row 4 [1, 0, 0, 0, 2, 3, 4] 3 (r427 P)
    (prepend_row (-6) [2, 0, 0, 0, 2, 3, 4] 2 (r397 P)
    (prepend_row 4 [3, 0, 0, 0, 2, 3, 4] 1 (r422 P)
    (prepend_row (-1) [4, 0, 0, 0, 2, 3, 4] 0 (r426 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 4] 4) t
  exact u

private theorem r429 : Row P [0, 0, 0, 1, 2, 3, 5] 2
    ⟨0, 48, 2178,
    895, 21380, 13796,
    0, -264, 31260,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 3, 5] 2 (r279 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 3, 5] 1 (r399 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 3, 5] 0 (r423 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 5] 2) t
  exact u

private theorem r430 : Row P [0, 0, 0, 0, 2, 3, 5] 3
    ⟨4, 679, 16536,
    5182, 114057, 56776,
    0, -2760, 102040,
    670, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 5] 3 (r321 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 5] 3 (r263 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 4] 3 (r277 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 3, 5] 2 (r429 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 3, 5] 1 (r399 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 3, 5] 0 (r423 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 5] 3) t
  exact u

private theorem r431 : Row P [0, 0, 0, 1, 2, 3, 6] 1
    ⟨0, 0, 33,
    11, 1298, 528,
    6930, 0, 3630,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 3, 6] 1 (r281 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 3, 6] 0 (r400 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 6] 1) t
  exact u

private theorem r432 : Row P [0, 0, 0, 0, 2, 3, 6] 2
    ⟨0, 5, 382,
    105, 7928, 2566,
    30670, -34, 12430,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 6] 2 (r323 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 6] 2 (r265 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 5] 2 (r279 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 3, 6] 1 (r431 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 3, 6] 0 (r400 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 6] 2) t
  exact u

private theorem r433 : Row P [0, 0, 0, 1, 2, 3, 7] 0
    ⟨0, 0, 0,
    0, 30, 10,
    610, 0, 210,
    0, 1100⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 3, 7] 0 (r282 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 7] 0) t
  exact u

private theorem r434 : Row P [0, 0, 0, 0, 2, 3, 7] 1
    ⟨0, 0, 4,
    1, 250, 68,
    2840, 0, 750,
    0, 4090⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 7] 1 (r325 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 7] 1 (r267 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 6] 1 (r281 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 3, 7] 0 (r433 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 7] 1) t
  exact u

private theorem r435 : Row P [0, 0, 0, 0, 2, 3, 8] 0
    ⟨0, 0, 0,
    0, 4, 1,
    130, 0, 30,
    0, 500⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 8] 0 (r327 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 8] 0 (r268 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 7] 0 (r282 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r436 : Row P [0, 0, 0, 0, 1, 2, 3] 7
    ⟨32142215, 64692110, 155513022,
    -774190165, -54328384, 286805873,
    8170220, 238017087, -47876940,
    5342400, -338060⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 3] 7 (r284 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 2, 3] 6 (r402 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 2, 3] 5 (r425 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 2, 3] 4 (r428 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 2, 3] 3 (r430 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 2, 3] 2 (r432 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 2, 3] 1 (r434 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 2, 3] 0 (r435 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r437 : Row P [0, 0, 0, 0, 0, 2, 3] 8
    ⟨290255770, -191674714, 1655991160,
    -4916775968, -636746725, 1670870871,
    110530650, 1898625960, -346952440,
    91869960, -5960930⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3] 8 (r330 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2] 8 (r270 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 2, 3] 7 (r436 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 2, 3] 6 (r402 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 2, 3] 5 (r425 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 2, 3] 4 (r428 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 2, 3] 3 (r430 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 2, 3] 2 (r432 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 2, 3] 1 (r434 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 2, 3] 0 (r435 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3] 8) t
  exact u

private theorem r438 : Row P [0, 0, 0, 1, 2, 4, 4] 2
    ⟨0, 72, 2070,
    1812, 0, 28450,
    0, -528, 0,
    32910, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 4, 4] 2 (r286 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 4, 4] 1 (r404 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 4, 4] 0 (r426 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 4, 4] 2) t
  exact u

private theorem r439 : Row P [0, 0, 0, 0, 2, 4, 4] 3
    ⟨6, 992, 15076,
    10974, 0, 125922,
    0, -5520, 0,
    120330, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 4, 4] 3 (r333 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 4] 3 (r277 P)
    (prepend_row 1 [0, 0, 0, 2, 4, 3] 3 (r277 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 4, 4] 2 (r438 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 4, 4] 1 (r404 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 4, 4] 0 (r426 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 4, 4] 3) t
  exact u

private theorem r440 : Row P [0, 0, 0, 1, 2, 4, 5] 1
    ⟨0, 0, 44,
    33, 605, 1584,
    0, 0, 3630,
    3630, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 4, 5] 1 (r288 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 4, 5] 0 (r405 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 4, 5] 1) t
  exact u

private theorem r441 : Row P [0, 0, 0, 0, 2, 4, 5] 2
    ⟨0, 10, 481,
    320, 3504, 7970,
    0, -102, 12890,
    13100, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 4, 5] 2 (r335 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 5] 2 (r279 P)
    (prepend_row 1 [0, 0, 0, 2, 4, 4] 2 (r286 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 4, 5] 1 (r440 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 4, 5] 0 (r405 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 4, 5] 2) t
  exact u

private theorem r442 : Row P [0, 0, 0, 1, 2, 4, 6] 0
    ⟨0, 0, 0,
    0, 30, 40,
    270, 0, 420,
    210, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 4, 6] 0 (r289 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 4, 6] 0) t
  exact u

private theorem r443 : Row P [0, 0, 0, 0, 2, 4, 6] 1
    ⟨0, 0, 7,
    4, 233, 272,
    1170, 0, 1500,
    750, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 4, 6] 1 (r337 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 6] 1 (r281 P)
    (prepend_row 1 [0, 0, 0, 2, 4, 5] 1 (r288 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 4, 6] 0 (r442 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 4, 6] 1) t
  exact u

private theorem r444 : Row P [0, 0, 0, 0, 2, 4, 7] 0
    ⟨0, 0, 0,
    0, 6, 5,
    115, 0, 90,
    30, 155⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 4, 7] 0 (r339 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 7] 0 (r282 P)
    (prepend_row 1 [0, 0, 0, 2, 4, 6] 0 (r289 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 2, 4, 7] 0) t
  exact u

private theorem r445 : Row P [0, 0, 0, 0, 1, 2, 4] 6
    ⟨462045, 9545855, 106274629,
    -41210517, -669225, -152217541,
    82975, 10277145, -2419740,
    31451520, -1705⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 4] 6 (r291 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 2, 4] 5 (r407 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 2, 4] 4 (r428 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 2, 4] 3 (r439 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 2, 4] 2 (r441 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 2, 4] 1 (r443 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 2, 4] 0 (r444 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 4] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r446 : Row P [0, 0, 0, 0, 0, 2, 4] 7
    ⟨4817680, 61577530, 685721876,
    -330028440, -9463115, -1029914481,
    1443530, 98414820, -23438885,
    237675520, -51635⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 4] 7 (r342 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3] 7 (r284 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 2, 4] 6 (r445 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 2, 4] 5 (r407 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 2, 4] 4 (r428 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 2, 4] 3 (r439 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 2, 4] 2 (r441 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 2, 4] 1 (r443 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 2, 4] 0 (r444 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 4] 7) t
  exact u

private theorem r447 : Row P [0, 0, 0, 1, 2, 5, 5] 0
    ⟨0, 0, 0,
    0, 20, 60,
    0, 0, 420,
    420, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 2, 5, 5] 0 (r292 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 5, 5] 0) t
  exact u

private theorem r448 : Row P [0, 0, 0, 0, 2, 5, 5] 1
    ⟨0, 0, 8,
    6, 150, 408,
    0, 0, 1500,
    1500, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 5, 5] 1 (r344 P)
    (prepend_row 1 [0, 0, 0, 2, 4, 5] 1 (r288 P)
    (prepend_row 1 [0, 0, 0, 2, 5, 4] 1 (r288 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 5, 5] 0 (r447 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 5, 5] 1) t
  exact u

private theorem r449 : Row P [0, 0, 0, 0, 2, 5, 6] 0
    ⟨0, 0, 0,
    0, 5, 10,
    36, 0, 120,
    90, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 5, 6] 0 (r346 P)
    (prepend_row 1 [0, 0, 0, 2, 4, 6] 0 (r289 P)
    (prepend_row 1 [0, 0, 0, 2, 5, 5] 0 (r292 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 2, 5, 6] 0) t
  exact u

private theorem r450 : Row P [0, 0, 0, 0, 1, 2, 5] 5
    ⟨3730, 224390, 5575810,
    -825840, 31858645, -8480710,
    396, 173790, -15347580,
    1620690, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 5] 5 (r294 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 2, 5] 4 (r409 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 2, 5] 3 (r430 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 2, 5] 2 (r441 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 2, 5] 1 (r448 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 2, 5] 0 (r449 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 5] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r451 : Row P [0, 0, 0, 0, 0, 2, 5] 6
    ⟨50195, 1845035, 38387940,
    -7982215, 181237297, -63950055,
    11581, 2130345, -98588560,
    13807580, -205⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 5] 6 (r349 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4] 6 (r291 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 2, 5] 5 (r450 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 2, 5] 4 (r409 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 2, 5] 3 (r430 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 2, 5] 2 (r441 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 2, 5] 1 (r448 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 2, 5] 0 (r449 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 5] 6) t
  exact u

private theorem r452 : Row P [0, 0, 0, 0, 1, 2, 6] 4
    ⟨14, 2550, 135516,
    -8376, 2105609, -199634,
    7271424, 1224, -955140,
    35010, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 6] 4 (r296 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 2, 6] 3 (r411 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 2, 6] 2 (r432 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 2, 6] 1 (r443 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 2, 6] 0 (r449 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 6] 4) t
  exact u

private theorem r453 : Row P [0, 0, 0, 0, 0, 2, 6] 5
    ⟨320, 27660, 1053505,
    -108280, 12700595, -1772950,
    36606632, 24750, -6723130,
    368190, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 6] 5 (r352 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 5] 5 (r294 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 2, 6] 4 (r452 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 2, 6] 3 (r411 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 2, 6] 2 (r432 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 2, 6] 1 (r443 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 2, 6] 0 (r449 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 6] 5) t
  exact u

private theorem r454 : Row P [0, 0, 0, 0, 1, 2, 7] 3
    ⟨0, 13, 1832,
    -36, 65478, -2393,
    615065, 0, -26010,
    330, 935545⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 7] 3 (r298 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 7] 2 (r413 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 7] 1 (r434 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 7] 0 (r444 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 7] 3) t
  exact u

private theorem r455 : Row P [0, 0, 0, 0, 0, 2, 7] 4
    ⟨1, 239, 17664,
    -847, 434269, -28515,
    3186829, 135, -216820,
    5480, 4084595⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 7] 4 (r354 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 6] 4 (r296 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 7] 3 (r454 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 7] 2 (r413 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 7] 1 (r434 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 7] 0 (r444 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 7] 4) t
  exact u

private theorem r456 : Row P [0, 0, 0, 0, 1, 2, 8] 2
    ⟨0, 0, 12,
    0, 1180, -11,
    25570, 0, -330,
    0, 105740⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 8] 2 (r300 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 8] 1 (r415 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 8] 0 (r435 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 8] 2) t
  exact u

private theorem r457 : Row P [0, 0, 0, 0, 0, 2, 8] 3
    ⟨0, 1, 185,
    -3, 9310, -264,
    139535, 0, -4070,
    40, 455905⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 8] 3 (r356 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 7] 3 (r298 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 8] 2 (r456 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 8] 1 (r415 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 8] 0 (r435 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 8] 3) t
  exact u

private theorem r458 : Row P [0, 0, 0, 0, 1, 2, 9] 1
    ⟨0, 0, 0,
    0, 11, 0,
    660, 0, 0,
    0, 6270⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 9] 1 (r302 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 9] 0 (r416 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 9] 1) t
  exact u

private theorem r459 : Row P [0, 0, 0, 0, 0, 2, 9] 2
    ⟨0, 0, 1,
    0, 130, -1,
    4000, 0, -40,
    0, 26670⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 9] 2 (r358 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 8] 2 (r300 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 9] 1 (r458 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 9] 0 (r416 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 9] 2) t
  exact u

private theorem r460 : Row P [0, 0, 0, 0, 1, 2, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    10, 0, 0,
    0, 260⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 2, 10] 0 (r303 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 10] 0) t
  exact u

private theorem r461 : Row P [0, 0, 0, 0, 0, 2, 10] 1
    ⟨0, 0, 0,
    0, 1, 0,
    80, 0, 0,
    0, 1090⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 10] 1 (r360 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 9] 1 (r302 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 10] 0 (r460 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 10] 1) t
  exact u

private theorem r462 : Row P [0, 0, 0, 0, 0, 2, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 35⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 11] 0 (r362 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 10] 0 (r303 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 11] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r463 : Row P [0, 0, 0, 0, 0, 1, 2] 10
    ⟨165263397390, -1576266000330, 1361886421935,
    2795863049640, -623914191555, -2256412189500,
    142426013503, -488459128500, 313248344040,
    211668299280, -12372003985⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 2] 10 (r305 P)
    (prepend_row 10 [2, 0, 0, 0, 0, 0, 2] 9 (r418 P)
    (prepend_row (-45) [3, 0, 0, 0, 0, 0, 2] 8 (r437 P)
    (prepend_row 120 [4, 0, 0, 0, 0, 0, 2] 7 (r446 P)
    (prepend_row (-210) [5, 0, 0, 0, 0, 0, 2] 6 (r451 P)
    (prepend_row 252 [6, 0, 0, 0, 0, 0, 2] 5 (r453 P)
    (prepend_row (-210) [7, 0, 0, 0, 0, 0, 2] 4 (r455 P)
    (prepend_row 120 [8, 0, 0, 0, 0, 0, 2] 3 (r457 P)
    (prepend_row (-45) [9, 0, 0, 0, 0, 0, 2] 2 (r459 P)
    (prepend_row 10 [10, 0, 0, 0, 0, 0, 2] 1 (r461 P)
    (prepend_row (-1) [11, 0, 0, 0, 0, 0, 2] 0 (r462 P)
    (done_row P))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2] 10) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r464 : Row P [0, 0, 0, 0, 0, 0, 2] 11
    ⟨1430696178780, -14337163151355, 12884218068205,
    27057706657245, -6162609470732, -22990041114370,
    1480161761453, -5154011349960, 3393361389000,
    2300762218095, -137100251815⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1] 11 (r365 P)
    (prepend_row 11 [1, 0, 0, 0, 0, 0, 2] 10 (r463 P)
    (prepend_row (-55) [2, 0, 0, 0, 0, 0, 2] 9 (r418 P)
    (prepend_row 165 [3, 0, 0, 0, 0, 0, 2] 8 (r437 P)
    (prepend_row (-330) [4, 0, 0, 0, 0, 0, 2] 7 (r446 P)
    (prepend_row 462 [5, 0, 0, 0, 0, 0, 2] 6 (r451 P)
    (prepend_row (-462) [6, 0, 0, 0, 0, 0, 2] 5 (r453 P)
    (prepend_row 330 [7, 0, 0, 0, 0, 0, 2] 4 (r455 P)
    (prepend_row (-165) [8, 0, 0, 0, 0, 0, 2] 3 (r457 P)
    (prepend_row 55 [9, 0, 0, 0, 0, 0, 2] 2 (r459 P)
    (prepend_row (-11) [10, 0, 0, 0, 0, 0, 2] 1 (r461 P)
    (prepend_row 1 [11, 0, 0, 0, 0, 0, 2] 0 (r462 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2] 11) t
  exact u

private theorem r465 : Row P [0, 0, 1, 3, 3, 3, 3] 0
    ⟨0, 0, 0,
    120, 0, 0,
    0, 280, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 3, 3, 3, 3] 0 (r306 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 3, 3, 3, 3] 0) t
  exact u

private theorem r466 : Row P [0, 0, 0, 3, 3, 3, 3] 1
    ⟨0, 24, 0,
    624, 0, 0,
    0, 784, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 3, 3, 3] 1 (r272 P)
    (prepend_row 1 [0, 0, 3, 2, 3, 3] 1 (r272 P)
    (prepend_row 1 [0, 0, 3, 3, 2, 3] 1 (r272 P)
    (prepend_row 1 [0, 0, 3, 3, 3, 2] 1 (r272 P)
    (prepend_row 1 [1, 0, 0, 3, 3, 3, 3] 0 (r465 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 3, 3, 3, 3] 1) t
  exact u

private theorem r467 : Row P [0, 0, 0, 3, 3, 3, 4] 0
    ⟨0, 0, 6,
    27, 0, 132,
    0, 73, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 2, 3, 3, 4] 0 (r273 P)
    (prepend_row 1 [0, 0, 3, 2, 3, 4] 0 (r273 P)
    (prepend_row 1 [0, 0, 3, 3, 2, 4] 0 (r273 P)
    (prepend_row 1 [0, 0, 3, 3, 3, 3] 0 (r306 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 3, 3, 3, 4] 0) t
  exact u

private theorem r468 : Row P [0, 0, 0, 1, 3, 3, 3] 3
    ⟨78, 8340, 66,
    69327, 0, 1452,
    0, 26633, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 3, 3, 3] 3 (r308 P)
    (prepend_row 3 [2, 0, 0, 0, 3, 3, 3] 2 (r420 P)
    (prepend_row (-3) [3, 0, 0, 0, 3, 3, 3] 1 (r466 P)
    (prepend_row 1 [4, 0, 0, 0, 3, 3, 3] 0 (r467 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 3, 3] 3) t
  exact u

private theorem r469 : Row P [0, 0, 0, 0, 3, 3, 3] 4
    ⟨1344, 65388, 2136,
    296940, -276, 24888,
    0, 26603, -900,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 3] 4 (r275 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 3] 4 (r275 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 2] 4 (r275 P)
    (prepend_row 4 [1, 0, 0, 0, 3, 3, 3] 3 (r468 P)
    (prepend_row (-6) [2, 0, 0, 0, 3, 3, 3] 2 (r420 P)
    (prepend_row 4 [3, 0, 0, 0, 3, 3, 3] 1 (r466 P)
    (prepend_row (-1) [4, 0, 0, 0, 3, 3, 3] 0 (r467 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 3] 4) t
  exact u

private theorem r470 : Row P [0, 0, 0, 1, 3, 3, 4] 2
    ⟨0, 144, 1830,
    3639, 0, 18180,
    0, 4309, 0,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 3, 3, 4] 2 (r310 P)
    (prepend_row 2 [2, 0, 0, 0, 3, 3, 4] 1 (r422 P)
    (prepend_row (-1) [3, 0, 0, 0, 3, 3, 4] 0 (r467 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 3, 4] 2) t
  exact u

private theorem r471 : Row P [0, 0, 0, 0, 3, 3, 4] 3
    ⟨12, 1754, 12484,
    19617, 0, 73748,
    0, 11141, 0,
    300, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 4] 3 (r277 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 4] 3 (r277 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 3] 3 (r308 P)
    (prepend_row 3 [1, 0, 0, 0, 3, 3, 4] 2 (r470 P)
    (prepend_row (-3) [2, 0, 0, 0, 3, 3, 4] 1 (r422 P)
    (prepend_row 1 [3, 0, 0, 0, 3, 3, 4] 0 (r467 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 4] 3) t
  exact u

private theorem r472 : Row P [0, 0, 0, 1, 3, 3, 5] 1
    ⟨0, 0, 66,
    77, 1012, 1540,
    0, 264, 3300,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 3, 3, 5] 1 (r312 P)
    (prepend_row 1 [2, 0, 0, 0, 3, 3, 5] 0 (r423 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 3, 5] 1) t
  exact u

private theorem r473 : Row P [0, 0, 0, 0, 3, 3, 5] 2
    ⟨0, 20, 640,
    596, 5480, 6720,
    0, 809, 11460,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 5] 2 (r279 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 5] 2 (r279 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 4] 2 (r310 P)
    (prepend_row 2 [1, 0, 0, 0, 3, 3, 5] 1 (r472 P)
    (prepend_row (-1) [2, 0, 0, 0, 3, 3, 5] 0 (r423 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 5] 2) t
  exact u

private theorem r474 : Row P [0, 0, 0, 1, 3, 3, 6] 0
    ⟨0, 0, 0,
    0, 60, 60,
    380, 10, 380,
    0, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 3, 3, 6] 0 (r313 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 3, 6] 0) t
  exact u

private theorem r475 : Row P [0, 0, 0, 0, 3, 3, 6] 1
    ⟨0, 0, 12,
    9, 388, 296,
    1640, 34, 1340,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 6] 1 (r281 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 6] 1 (r281 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 5] 1 (r312 P)
    (prepend_row 1 [1, 0, 0, 0, 3, 3, 6] 0 (r474 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 6] 1) t
  exact u

private theorem r476 : Row P [0, 0, 0, 0, 3, 3, 7] 0
    ⟨0, 0, 0,
    0, 12, 8,
    160, 1, 80,
    0, 220⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 7] 0 (r282 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 7] 0 (r282 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 6] 0 (r313 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 7] 0) t
  exact u

private theorem r477 : Row P [0, 0, 0, 0, 1, 3, 3] 6
    ⟨821600, 13777160, 3399784,
    -11769672, -1044936, 19626704,
    116320, -23985593, -2152600,
    36000, -2420⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 3, 3] 6 (r315 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 3, 3] 5 (r425 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 3, 3] 4 (r469 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 3, 3] 3 (r471 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 3, 3] 2 (r473 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 3, 3] 1 (r475 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 3, 3] 0 (r476 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r478 : Row P [0, 0, 0, 0, 0, 3, 3] 7
    ⟨8253910, 80464160, 40977440,
    -170483579, -14270110, 154429810,
    2017120, -105660281, -20229860,
    1059800, -72980⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3] 7 (r284 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2] 7 (r284 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 3, 3] 6 (r477 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 3, 3] 5 (r425 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 3, 3] 4 (r469 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 3, 3] 3 (r471 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 3, 3] 2 (r473 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 3, 3] 1 (r475 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 3, 3] 0 (r476 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3] 7) t
  exact u

private theorem r479 : Row P [0, 0, 0, 1, 3, 4, 4] 1
    ⟨0, 0, 66,
    132, 0, 2222,
    0, 528, 0,
    1650, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 3, 4, 4] 1 (r317 P)
    (prepend_row 1 [2, 0, 0, 0, 3, 4, 4] 0 (r426 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 4, 4] 1) t
  exact u

private theorem r480 : Row P [0, 0, 0, 0, 3, 4, 4] 2
    ⟨0, 30, 602,
    1004, 0, 9604,
    0, 1666, 0,
    5880, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 4, 4] 2 (r286 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 4] 2 (r310 P)
    (prepend_row 1 [0, 0, 0, 3, 4, 3] 2 (r310 P)
    (prepend_row 2 [1, 0, 0, 0, 3, 4, 4] 1 (r479 P)
    (prepend_row (-1) [2, 0, 0, 0, 3, 4, 4] 0 (r426 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 3, 4, 4] 2) t
  exact u

private theorem r481 : Row P [0, 0, 0, 1, 3, 4, 5] 0
    ⟨0, 0, 0,
    0, 30, 130,
    0, 30, 250,
    190, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 3, 4, 5] 0 (r318 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 4, 5] 0) t
  exact u

private theorem r482 : Row P [0, 0, 0, 0, 3, 4, 5] 1
    ⟨0, 0, 16,
    22, 177, 616,
    0, 102, 880,
    670, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 4, 5] 1 (r288 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 5] 1 (r312 P)
    (prepend_row 1 [0, 0, 0, 3, 4, 4] 1 (r317 P)
    (prepend_row 1 [1, 0, 0, 0, 3, 4, 5] 0 (r481 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 3, 4, 5] 1) t
  exact u

private theorem r483 : Row P [0, 0, 0, 0, 3, 4, 6] 0
    ⟨0, 0, 0,
    0, 12, 23,
    65, 4, 105,
    40, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 4, 6] 0 (r289 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 6] 0 (r313 P)
    (prepend_row 1 [0, 0, 0, 3, 4, 5] 0 (r318 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 3, 4, 6] 0) t
  exact u

private theorem r484 : Row P [0, 0, 0, 0, 1, 3, 4] 5
    ⟨10245, 521165, 4030740,
    953795, -10488, 5772493,
    715, -1957561, -51645,
    727640, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 3, 4] 5 (r320 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 3, 4] 4 (r428 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 3, 4] 3 (r471 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 3, 4] 2 (r480 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 3, 4] 1 (r482 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 3, 4] 0 (r483 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 4] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r485 : Row P [0, 0, 0, 0, 0, 3, 4] 6
    ⟨129200, 3920100, 26441745,
    602520, -190275, 18751956,
    20810, -10809410, -639875,
    6138140, -375⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 4] 6 (r291 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3] 6 (r315 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 3, 4] 5 (r484 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 3, 4] 4 (r428 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 3, 4] 3 (r471 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 3, 4] 2 (r480 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 3, 4] 1 (r482 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 3, 4] 0 (r483 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 4] 6) t
  exact u

private theorem r486 : Row P [0, 0, 0, 0, 3, 5, 5] 0
    ⟨0, 0, 0,
    0, 8, 32,
    0, 6, 92,
    80, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 5, 5] 0 (r292 P)
    (prepend_row 1 [0, 0, 0, 3, 4, 5] 0 (r318 P)
    (prepend_row 1 [0, 0, 0, 3, 5, 4] 0 (r318 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 3, 5, 5] 0) t
  exact u

private theorem r487 : Row P [0, 0, 0, 0, 1, 3, 5] 4
    ⟨56, 8786, 209008,
    51840, 1405448, 573536,
    0, -64362, 1044908,
    31280, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 3, 5] 4 (r322 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 3, 5] 3 (r430 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 3, 5] 2 (r473 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 3, 5] 1 (r482 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 3, 5] 0 (r486 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 5] 4) t
  exact u

private theorem r488 : Row P [0, 0, 0, 0, 0, 3, 5] 5
    ⟨1161, 85475, 1508510,
    206965, 7992115, 2118925,
    101, -409145, 3234657,
    325510, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 5] 5 (r294 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4] 5 (r320 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 3, 5] 4 (r487 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 3, 5] 3 (r430 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 3, 5] 2 (r473 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 3, 5] 1 (r482 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 3, 5] 0 (r486 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 5] 5) t
  exact u

private theorem r489 : Row P [0, 0, 0, 0, 1, 3, 6] 3
    ⟨0, 65, 4690,
    1158, 94272, 26803,
    361705, -1180, 131925,
    440, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 3, 6] 3 (r324 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 3, 6] 2 (r432 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 3, 6] 1 (r475 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 3, 6] 0 (r483 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 6] 3) t
  exact u

private theorem r490 : Row P [0, 0, 0, 0, 0, 3, 6] 4
    ⟨5, 1029, 40700,
    6857, 576335, 116203,
    1776199, -9169, 455863,
    7230, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 6] 4 (r296 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 5] 4 (r322 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 3, 6] 3 (r489 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 3, 6] 2 (r432 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 3, 6] 1 (r475 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 3, 6] 0 (r483 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 6] 4) t
  exact u

private theorem r491 : Row P [0, 0, 0, 0, 1, 3, 7] 2
    ⟨0, 0, 48,
    12, 2868, 728,
    32320, -11, 8120,
    0, 46660⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 3, 7] 2 (r326 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 3, 7] 1 (r434 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 3, 7] 0 (r476 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 7] 2) t
  exact u

private theorem r492 : Row P [0, 0, 0, 0, 0, 3, 7] 3
    ⟨0, 6, 630,
    117, 20010, 3786,
    162730, -130, 29885,
    70, 198975⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 7] 3 (r298 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 6] 3 (r324 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 3, 7] 2 (r491 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 3, 7] 1 (r434 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 3, 7] 0 (r476 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 7] 3) t
  exact u

private theorem r493 : Row P [0, 0, 0, 0, 1, 3, 8] 1
    ⟨0, 0, 0,
    0, 44, 11,
    1430, 0, 330,
    0, 5500⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 3, 8] 1 (r328 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 3, 8] 0 (r435 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 8] 1) t
  exact u

private theorem r494 : Row P [0, 0, 0, 0, 0, 3, 8] 2
    ⟨0, 0, 5,
    1, 420, 80,
    7530, -1, 1270,
    0, 23140⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 8] 2 (r300 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 7] 2 (r326 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 3, 8] 1 (r493 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 3, 8] 0 (r435 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 8] 2) t
  exact u

private theorem r495 : Row P [0, 0, 0, 0, 1, 3, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    40, 0, 10,
    0, 340⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 3, 9] 0 (r329 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 9] 0) t
  exact u

private theorem r496 : Row P [0, 0, 0, 0, 0, 3, 9] 1
    ⟨0, 0, 0,
    0, 5, 1,
    230, 0, 40,
    0, 1410⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 9] 1 (r302 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 8] 1 (r328 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 3, 9] 0 (r495 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 9] 1) t
  exact u

private theorem r497 : Row P [0, 0, 0, 0, 0, 3, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    5, 0, 1,
    0, 60⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 10] 0 (r303 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 9] 0 (r329 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r498 : Row P [0, 0, 0, 0, 0, 1, 3] 9
    ⟨4603642554, -11606535486, 35333620380,
    -73559720088, -15531407460, 19298388708,
    3238303303, 44669043876, -6339627133,
    3639502440, -225880980⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 3] 9 (r331 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 3] 8 (r437 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 3] 7 (r478 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 3] 6 (r485 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 3] 5 (r488 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 3] 4 (r490 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 3] 3 (r492 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 3] 2 (r494 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 3] 1 (r496 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 3] 0 (r497 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r499 : Row P [0, 0, 0, 0, 0, 0, 3] 10
    ⟨41604886092, -176286028800, 349992760170,
    -387734527845, -161405480145, 5885896420,
    35865243368, 323162065785, -30413964577,
    43991706960, -2780642695⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2] 10 (r305 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 3] 9 (r498 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 3] 8 (r437 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 3] 7 (r478 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 3] 6 (r485 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 3] 5 (r488 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 3] 4 (r490 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 3] 3 (r492 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 3] 2 (r494 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 3] 1 (r496 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 3] 0 (r497 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3] 10) t
  exact u

private theorem r500 : Row P [0, 0, 0, 1, 4, 4, 4] 0
    ⟨0, 0, 0,
    0, 0, 180,
    0, 60, 0,
    180, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 4, 4, 4] 0 (r332 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 4, 4, 4] 0) t
  exact u

private theorem r501 : Row P [0, 0, 0, 0, 4, 4, 4] 1
    ⟨0, 0, 18,
    36, 0, 786,
    0, 204, 0,
    630, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 3, 4, 4] 1 (r317 P)
    (prepend_row 1 [0, 0, 0, 4, 3, 4] 1 (r317 P)
    (prepend_row 1 [0, 0, 0, 4, 4, 3] 1 (r317 P)
    (prepend_row 1 [1, 0, 0, 0, 4, 4, 4] 0 (r500 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 4, 4, 4] 1) t
  exact u

private theorem r502 : Row P [0, 0, 0, 0, 4, 4, 5] 0
    ⟨0, 0, 0,
    0, 6, 44,
    0, 12, 50,
    56, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 3, 4, 5] 0 (r318 P)
    (prepend_row 1 [0, 0, 0, 4, 3, 5] 0 (r318 P)
    (prepend_row 1 [0, 0, 0, 4, 4, 4] 0 (r332 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 4, 4, 5] 0) t
  exact u

private theorem r503 : Row P [0, 0, 0, 0, 1, 4, 4] 4
    ⟨84, 12808, 190004,
    118716, -66, 1443404,
    0, -130452, -550,
    1493744, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 4, 4] 4 (r334 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 4, 4] 3 (r439 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 4, 4] 2 (r480 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 4, 4] 1 (r501 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 4, 4] 0 (r502 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 4, 4] 4) t
  exact u

private theorem r504 : Row P [0, 0, 0, 0, 0, 4, 4] 5
    ⟨1710, 121650, 1327550,
    597350, -2070, 6745680,
    130, -853030, -11290,
    6432106, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 4] 5 (r320 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 3] 5 (r320 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 4, 4] 4 (r503 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 4, 4] 3 (r439 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 4, 4] 2 (r480 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 4, 4] 1 (r501 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 4, 4] 0 (r502 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 4] 5) t
  exact u

private theorem r505 : Row P [0, 0, 0, 0, 1, 4, 5] 3
    ⟨0, 130, 5885,
    3654, 41547, 89926,
    0, -3540, 147880,
    155506, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 4, 5] 3 (r336 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 4, 5] 2 (r441 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 4, 5] 1 (r482 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 4, 5] 0 (r502 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 4, 5] 3) t
  exact u

private theorem r506 : Row P [0, 0, 0, 0, 0, 4, 5] 4
    ⟨10, 1981, 48706,
    24314, 244000, 452160,
    0, -27957, 587808,
    653172, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 5] 4 (r322 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 4] 4 (r334 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 4, 5] 3 (r505 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 4, 5] 2 (r441 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 4, 5] 1 (r482 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 4, 5] 0 (r502 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 5] 4) t
  exact u

private theorem r507 : Row P [0, 0, 0, 0, 1, 4, 6] 2
    ⟨0, 0, 84,
    48, 2664, 3011,
    13325, -44, 16845,
    8560, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 4, 6] 2 (r338 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 4, 6] 1 (r443 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 4, 6] 0 (r483 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 4, 6] 2) t
  exact u

private theorem r508 : Row P [0, 0, 0, 0, 0, 4, 6] 3
    ⟨0, 15, 1038,
    495, 17625, 17019,
    63985, -520, 67175,
    35326, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 6] 3 (r324 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 5] 3 (r336 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 4, 6] 2 (r507 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 4, 6] 1 (r443 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 4, 6] 0 (r483 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 6] 3) t
  exact u

private theorem r509 : Row P [0, 0, 0, 0, 1, 4, 7] 1
    ⟨0, 0, 0,
    0, 66, 55,
    1265, 0, 990,
    330, 1705⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 4, 7] 1 (r340 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 4, 7] 0 (r444 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 4, 7] 1) t
  exact u

private theorem r510 : Row P [0, 0, 0, 0, 0, 4, 7] 2
    ⟨0, 0, 11,
    5, 585, 414,
    6200, -5, 3955,
    1340, 7125⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 7] 2 (r326 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 6] 2 (r338 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 4, 7] 1 (r509 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 4, 7] 0 (r444 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 7] 2) t
  exact u

private theorem r511 : Row P [0, 0, 0, 0, 1, 4, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    60, 0, 40,
    10, 210⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 4, 8] 0 (r341 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 4, 8] 0) t
  exact u

private theorem r512 : Row P [0, 0, 0, 0, 0, 4, 8] 1
    ⟨0, 0, 0,
    0, 10, 6,
    305, 0, 160,
    40, 865⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 8] 1 (r328 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 7] 1 (r340 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 4, 8] 0 (r511 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 8] 1) t
  exact u

private theorem r513 : Row P [0, 0, 0, 0, 0, 4, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    10, 0, 5,
    1, 55⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 9] 0 (r329 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 8] 0 (r341 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r514 : Row P [0, 0, 0, 0, 0, 1, 4] 8
    ⟨74507300, 755758710, 10084793348,
    -5850675880, -247702440, -18764897016,
    48504730, 2615414970, -582730495,
    5127256141, -2521565⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 4] 8 (r343 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 4] 7 (r446 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 4] 6 (r485 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 4] 5 (r504 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 4] 4 (r506 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 4] 3 (r508 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 4] 2 (r510 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 4] 1 (r512 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 4] 0 (r513 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r515 : Row P [0, 0, 0, 0, 0, 0, 4] 9
    ⟨735545244, 4168906056, 70123915836,
    -44343844686, -2811325005, -130176634005,
    591553644, 21655335738, -4738438263,
    37611058222, -36511445⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3] 9 (r331 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 4] 8 (r514 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 4] 7 (r446 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 4] 6 (r485 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 4] 5 (r504 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 4] 4 (r506 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 4] 3 (r508 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 4] 2 (r510 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 4] 1 (r512 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 4] 0 (r513 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4] 9) t
  exact u

private theorem r516 : Row P [0, 0, 0, 0, 1, 5, 5] 2
    ⟨0, 0, 96,
    72, 1712, 4544,
    0, -66, 16988,
    17120, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 5, 5] 2 (r345 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 5, 5] 1 (r448 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 5, 5] 0 (r486 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 5, 5] 2) t
  exact u

private theorem r517 : Row P [0, 0, 0, 0, 0, 5, 5] 3
    ⟨0, 20, 1162,
    750, 11006, 26004,
    0, -780, 68916,
    70572, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 4, 5] 3 (r336 P)
    (prepend_row 1 [0, 0, 0, 0, 5, 4] 3 (r336 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 5, 5] 2 (r516 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 5, 5] 1 (r448 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 5, 5] 0 (r486 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 5, 5] 3) t
  exact u

private theorem r518 : Row P [0, 0, 0, 0, 1, 5, 6] 1
    ⟨0, 0, 0,
    0, 55, 110,
    396, 0, 1320,
    990, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 5, 6] 1 (r347 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 5, 6] 0 (r449 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 5, 6] 1) t
  exact u

private theorem r519 : Row P [0, 0, 0, 0, 0, 5, 6] 2
    ⟨0, 0, 15,
    10, 468, 835,
    1861, -10, 5323,
    4020, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 4, 6] 2 (r338 P)
    (prepend_row 1 [0, 0, 0, 0, 5, 5] 2 (r345 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 5, 6] 1 (r518 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 5, 6] 0 (r449 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 5, 6] 2) t
  exact u

private theorem r520 : Row P [0, 0, 0, 0, 1, 5, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    40, 0, 70,
    40, 50⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 5, 7] 0 (r348 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 5, 7] 0) t
  exact u

private theorem r521 : Row P [0, 0, 0, 0, 0, 5, 7] 1
    ⟨0, 0, 0,
    0, 11, 15,
    191, 0, 280,
    160, 205⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 4, 7] 1 (r340 P)
    (prepend_row 1 [0, 0, 0, 0, 5, 6] 1 (r347 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 5, 7] 0 (r520 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 5, 7] 1) t
  exact u

private theorem r522 : Row P [0, 0, 0, 0, 0, 5, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    10, 0, 11,
    5, 26⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 4, 8] 0 (r341 P)
    (prepend_row 1 [0, 0, 0, 0, 5, 7] 0 (r348 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 5, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r523 : Row P [0, 0, 0, 0, 0, 1, 5] 7
    ⟨761124, 24803905, 539145775,
    -148138270, 2476305615, -1181103420,
    494240, 64366155, -1844571923,
    313291705, -16934⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 5] 7 (r350 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 5] 6 (r451 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 5] 5 (r488 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 5] 4 (r506 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 5] 3 (r517 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 5] 2 (r519 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 5] 1 (r521 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 5] 0 (r522 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 5] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r524 : Row P [0, 0, 0, 0, 0, 0, 5] 8
    ⟨8696688, 188041980, 3846275272,
    -1274209860, 15150772364, -8604541736,
    6996708, 591408510, -11889889936,
    2404198962, -320753⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 4] 8 (r343 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 5] 7 (r523 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 5] 6 (r451 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 5] 5 (r488 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 5] 4 (r506 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 5] 3 (r517 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 5] 2 (r519 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 5] 1 (r521 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 5] 0 (r522 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 5] 8) t
  exact u

private theorem r525 : Row P [0, 0, 0, 0, 1, 6, 6] 0
    ⟨0, 0, 0,
    0, 0, 0,
    20, 0, 80,
    60, 0⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 6, 6] 0 (r351 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 6, 6] 0) t
  exact u

private theorem r526 : Row P [0, 0, 0, 0, 0, 6, 6] 1
    ⟨0, 0, 0,
    0, 10, 20,
    92, 0, 320,
    240, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 5, 6] 1 (r347 P)
    (prepend_row 1 [0, 0, 0, 0, 6, 5] 1 (r347 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 6, 6] 0 (r525 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 6, 6] 1) t
  exact u

private theorem r527 : Row P [0, 0, 0, 0, 0, 6, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    6, 0, 15,
    10, 5⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 5, 7] 0 (r348 P)
    (prepend_row 1 [0, 0, 0, 0, 6, 6] 0 (r351 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 6, 7] 0) t
  exact u

private theorem r528 : Row P [0, 0, 0, 0, 0, 1, 6] 6
    ⟨4795, 377475, 14333415,
    -2119935, 167809485, -33973020,
    477722448, 930735, -129734565,
    9211240, -55⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 6] 6 (r353 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 6] 5 (r453 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 6] 4 (r490 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 6] 3 (r508 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 6] 2 (r519 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 6] 1 (r526 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 6] 0 (r527 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 6] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r529 : Row P [0, 0, 0, 0, 0, 0, 6] 7
    ⟨70399, 3458455, 109643240,
    -21216930, 1064249949, -267479205,
    2635321551, 9873780, -863722113,
    76146085, -1789⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 5] 7 (r350 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 6] 6 (r528 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 6] 5 (r453 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 6] 4 (r490 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 6] 3 (r508 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 6] 2 (r519 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 6] 1 (r526 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 6] 0 (r527 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 6] 7) t
  exact u

private theorem r530 : Row P [0, 0, 0, 0, 0, 1, 7] 5
    ⟨15, 3285, 234230,
    -18205, 5553990, -588720,
    40091406, 8175, -4482135,
    165410, 51809755⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 7] 5 (r355 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 7] 4 (r455 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 7] 3 (r492 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 7] 2 (r510 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 7] 1 (r521 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 7] 0 (r527 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 7] 5) t
  exact u

private theorem r531 : Row P [0, 0, 0, 0, 0, 0, 7] 6
    ⟨370, 38910, 2013090,
    -231975, 37191936, -5227020,
    224256072, 109995, -31482810,
    1538800, 253463450⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 6] 6 (r353 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 7] 5 (r530 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 7] 4 (r455 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 7] 3 (r492 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 7] 2 (r510 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 7] 1 (r521 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 7] 0 (r527 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 7] 6) t
  exact u

private theorem r532 : Row P [0, 0, 0, 0, 0, 1, 8] 4
    ⟨0, 14, 2410,
    -78, 115560, -6372,
    1692670, 36, -97381,
    1865, 5578754⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 8] 4 (r357 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 8] 3 (r457 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 8] 2 (r494 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 8] 1 (r512 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 8] 0 (r522 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 8] 4) t
  exact u

private theorem r533 : Row P [0, 0, 0, 0, 0, 0, 8] 5
    ⟨1, 275, 25460,
    -1635, 846545, -69685,
    9714136, 795, -748029,
    21340, 26892451⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 7] 5 (r355 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 8] 4 (r532 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 8] 3 (r457 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 8] 2 (r494 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 8] 1 (r512 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 8] 0 (r522 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 8] 5) t
  exact u

private theorem r534 : Row P [0, 0, 0, 0, 0, 1, 9] 3
    ⟨0, 0, 13,
    0, 1575, -36,
    46820, 0, -1385,
    11, 314885⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 9] 3 (r359 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 9] 2 (r459 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 9] 1 (r496 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 9] 0 (r513 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 9] 3) t
  exact u

private theorem r535 : Row P [0, 0, 0, 0, 0, 0, 9] 4
    ⟨0, 1, 216,
    -6, 13620, -620,
    282040, 3, -12556,
    198, 1494159⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 8] 4 (r357 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 9] 3 (r534 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 9] 2 (r459 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 9] 1 (r496 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 9] 0 (r513 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 9] 4) t
  exact u

private theorem r536 : Row P [0, 0, 0, 0, 0, 1, 10] 2
    ⟨0, 0, 0,
    0, 12, 0,
    905, 0, -11,
    0, 12420⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 10] 2 (r361 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 10] 1 (r461 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 10] 0 (r497 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 10] 2) t
  exact u

private theorem r537 : Row P [0, 0, 0, 0, 0, 0, 10] 3
    ⟨0, 0, 1,
    0, 153, -3,
    6030, 0, -147,
    1, 57955⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 9] 3 (r359 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 10] 2 (r536 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 10] 1 (r461 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 10] 0 (r497 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 10] 3) t
  exact u

private theorem r538 : Row P [0, 0, 0, 0, 0, 1, 11] 1
    ⟨0, 0, 0,
    0, 0, 0,
    11, 0, 0,
    0, 385⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 11] 1 (r363 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 11] 0 (r462 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 11] 1) t
  exact u

private theorem r539 : Row P [0, 0, 0, 0, 0, 0, 11] 2
    ⟨0, 0, 0,
    0, 1, 0,
    96, 0, -1,
    0, 1765⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 10] 2 (r361 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 11] 1 (r538 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 11] 0 (r462 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 11] 2) t
  exact u

private theorem r540 : Row P [0, 0, 0, 0, 0, 1, 12] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 10⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 12] 0 (r364 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 12] 0) t
  exact u

private theorem r541 : Row P [0, 0, 0, 0, 0, 0, 12] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 45⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 11] 1 (r363 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 12] 0 (r540 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 12] 1) t
  exact u

private theorem r542 : Row P [0, 0, 0, 0, 0, 0, 13] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 12] 0 (r364 P)
    (done_row P))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 13] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r543 : Row P [0, 0, 0, 0, 0, 0, 1] 12
    ⟨24700857449928, -281570602879665, 268036862984660,
    632013700667580, -137679922027956, -589662009542100,
    36283738189260, -154818938026335, 98498213628804,
    66980909845740, -3819468004967⟩ := by
  have t := (prepend_row 10 [0, 0, 0, 0, 0, 0] 12 (r366 P)
    (prepend_row 12 [2, 0, 0, 0, 0, 0, 0] 11 (r464 P)
    (prepend_row (-66) [3, 0, 0, 0, 0, 0, 0] 10 (r499 P)
    (prepend_row 220 [4, 0, 0, 0, 0, 0, 0] 9 (r515 P)
    (prepend_row (-495) [5, 0, 0, 0, 0, 0, 0] 8 (r524 P)
    (prepend_row 792 [6, 0, 0, 0, 0, 0, 0] 7 (r529 P)
    (prepend_row (-924) [7, 0, 0, 0, 0, 0, 0] 6 (r531 P)
    (prepend_row 792 [8, 0, 0, 0, 0, 0, 0] 5 (r533 P)
    (prepend_row (-495) [9, 0, 0, 0, 0, 0, 0] 4 (r535 P)
    (prepend_row 220 [10, 0, 0, 0, 0, 0, 0] 3 (r537 P)
    (prepend_row (-66) [11, 0, 0, 0, 0, 0, 0] 2 (r539 P)
    (prepend_row 12 [12, 0, 0, 0, 0, 0, 0] 1 (r541 P)
    (prepend_row (-1) [13, 0, 0, 0, 0, 0, 0] 0 (r542 P)
    (done_row P))))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0] 12) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r544 : Row P [0, 0, 0, 0, 0, 0, 0] 13
    ⟨220900999943481, -2595281541960965, 2534234969391268,
    6024886867593165, -1335571784915862, -5788247188659364,
    361929792064529, -1532948136207345, 996610966395538,
    679948247184778, -39327447708379⟩ := by
  have t := (prepend_row 13 [1, 0, 0, 0, 0, 0, 0] 12 (r543 P)
    (prepend_row (-78) [2, 0, 0, 0, 0, 0, 0] 11 (r464 P)
    (prepend_row 286 [3, 0, 0, 0, 0, 0, 0] 10 (r499 P)
    (prepend_row (-715) [4, 0, 0, 0, 0, 0, 0] 9 (r515 P)
    (prepend_row 1287 [5, 0, 0, 0, 0, 0, 0] 8 (r524 P)
    (prepend_row (-1716) [6, 0, 0, 0, 0, 0, 0] 7 (r529 P)
    (prepend_row 1716 [7, 0, 0, 0, 0, 0, 0] 6 (r531 P)
    (prepend_row (-1287) [8, 0, 0, 0, 0, 0, 0] 5 (r533 P)
    (prepend_row 715 [9, 0, 0, 0, 0, 0, 0] 4 (r535 P)
    (prepend_row (-286) [10, 0, 0, 0, 0, 0, 0] 3 (r537 P)
    (prepend_row 78 [11, 0, 0, 0, 0, 0, 0] 2 (r539 P)
    (prepend_row (-13) [12, 0, 0, 0, 0, 0, 0] 1 (r541 P)
    (prepend_row 1 [13, 0, 0, 0, 0, 0, 0] 0 (r542 P)
    (done_row P))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0] 13) t
  exact u

private theorem r545 : Row P [0, 2, 2, 2, 2, 2, 2, 2] 0
    ⟨70, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [1, 2, 2, 2, 2, 2, 2] 0 (r367 P)
    (prepend_row 1 [2, 1, 2, 2, 2, 2, 2] 0 (r367 P)
    (prepend_row 1 [2, 2, 1, 2, 2, 2, 2] 0 (r367 P)
    (prepend_row 1 [2, 2, 2, 1, 2, 2, 2] 0 (r367 P)
    (prepend_row 1 [2, 2, 2, 2, 1, 2, 2] 0 (r367 P)
    (prepend_row 1 [2, 2, 2, 2, 2, 1, 2] 0 (r367 P)
    (prepend_row 1 [2, 2, 2, 2, 2, 2, 1] 0 (r367 P)
    (done_row P))))))))
  have u := assemble (string_row P [2, 2, 2, 2, 2, 2, 2] 0) t
  exact u

private theorem r546 : Row P [0, 1, 2, 2, 2, 2, 2, 2] 1
    ⟨840, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 2, 2, 2, 2, 2, 2] 1 (r368 P)
    (prepend_row 1 [2, 0, 2, 2, 2, 2, 2, 2] 0 (r545 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 2, 2, 2] 1) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r547 : Row P [0, 0, 2, 2, 2, 2, 2, 2] 2
    ⟨6584, -2970, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 2, 2] 2 (r370 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 2, 2] 2 (r370 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 2, 2] 2 (r370 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 2, 2] 2 (r370 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 1, 2] 2 (r370 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 1] 2 (r370 P)
    (prepend_row 2 [1, 0, 2, 2, 2, 2, 2, 2] 1 (r546 P)
    (prepend_row (-1) [2, 0, 2, 2, 2, 2, 2, 2] 0 (r545 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 2, 2] 2) t
  exact u

private theorem r548 : Row P [0, 1, 2, 2, 2, 2, 2, 3] 0
    ⟨11, 495, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 2, 2, 2, 2, 2, 3] 0 (r369 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 2, 2, 3] 0) t
  exact u

private theorem r549 : Row P [0, 0, 2, 2, 2, 2, 2, 3] 1
    ⟨136, 2970, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 2, 3] 1 (r372 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 2, 3] 1 (r372 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 2, 3] 1 (r372 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 2, 3] 1 (r372 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 1, 3] 1 (r372 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 2] 1 (r368 P)
    (prepend_row 1 [1, 0, 2, 2, 2, 2, 2, 3] 0 (r548 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 2, 3] 1) t
  exact u

private theorem r550 : Row P [0, 0, 2, 2, 2, 2, 2, 4] 0
    ⟨1, 95, 1600,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 2, 4] 0 (r374 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 2, 4] 0 (r374 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 2, 4] 0 (r374 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 2, 4] 0 (r374 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 1, 4] 0 (r374 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 3] 0 (r369 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 2, 4] 0) t
  exact u

private theorem r551 : Row P [0, 0, 1, 2, 2, 2, 2, 2] 3
    ⟨88788, -114690, 19200,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 2, 2, 2, 2, 2] 3 (r371 P)
    (prepend_row 3 [2, 0, 0, 2, 2, 2, 2, 2] 2 (r547 P)
    (prepend_row (-3) [3, 0, 0, 2, 2, 2, 2, 2] 1 (r549 P)
    (prepend_row 1 [4, 0, 0, 2, 2, 2, 2, 2] 0 (r550 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 2] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r552 : Row P [0, 0, 0, 2, 2, 2, 2, 2] 4
    ⟨734151, -1534110, 455460,
    172800, -41580, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2] 4 (r377 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2] 4 (r377 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2] 4 (r377 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2] 4 (r377 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1] 4 (r377 P)
    (prepend_row 4 [1, 0, 0, 2, 2, 2, 2, 2] 3 (r551 P)
    (prepend_row (-6) [2, 0, 0, 2, 2, 2, 2, 2] 2 (r547 P)
    (prepend_row 4 [3, 0, 0, 2, 2, 2, 2, 2] 1 (r549 P)
    (prepend_row (-1) [4, 0, 0, 2, 2, 2, 2, 2] 0 (r550 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2] 4) t
  exact u

private theorem r553 : Row P [0, 0, 2, 2, 2, 2, 3, 3] 0
    ⟨2, 170, 0,
    960, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 3, 3] 0 (r379 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 3, 3] 0 (r379 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 3, 3] 0 (r379 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 3, 3] 0 (r379 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 3] 0 (r369 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 3, 2] 0 (r369 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 3, 3] 0) t
  exact u

private theorem r554 : Row P [0, 0, 1, 2, 2, 2, 2, 3] 2
    ⟨1744, 36570, 0,
    -11520, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 2, 2, 2, 2, 3] 2 (r373 P)
    (prepend_row 2 [2, 0, 0, 2, 2, 2, 2, 3] 1 (r549 P)
    (prepend_row (-1) [3, 0, 0, 2, 2, 2, 2, 3] 0 (r553 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 3] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r555 : Row P [0, 0, 0, 2, 2, 2, 2, 3] 3
    ⟨17923, 222247, 4196,
    -169596, 0, 16632,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 3] 3 (r382 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 3] 3 (r382 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 3] 3 (r382 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 3] 3 (r382 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2] 3 (r371 P)
    (prepend_row 3 [1, 0, 0, 2, 2, 2, 2, 3] 2 (r554 P)
    (prepend_row (-3) [2, 0, 0, 2, 2, 2, 2, 3] 1 (r549 P)
    (prepend_row 1 [3, 0, 0, 2, 2, 2, 2, 3] 0 (r553 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 3] 3) t
  exact u

private theorem r556 : Row P [0, 0, 1, 2, 2, 2, 2, 4] 1
    ⟨12, 1140, 19200,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 2, 2, 2, 2, 4] 1 (r375 P)
    (prepend_row 1 [2, 0, 0, 2, 2, 2, 2, 4] 0 (r550 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 4] 1) t
  exact u

private theorem r557 : Row P [0, 0, 0, 2, 2, 2, 2, 4] 2
    ⟨205, 9413, 111004,
    -3204, 0, -16632,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 4] 2 (r384 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 4] 2 (r384 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 4] 2 (r384 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 4] 2 (r384 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 3] 2 (r373 P)
    (prepend_row 2 [1, 0, 0, 2, 2, 2, 2, 4] 1 (r556 P)
    (prepend_row (-1) [2, 0, 0, 2, 2, 2, 2, 4] 0 (r550 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 4] 2) t
  exact u

private theorem r558 : Row P [0, 0, 1, 2, 2, 2, 2, 5] 0
    ⟨0, 11, 748,
    0, 8316, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 2, 2, 2, 2, 5] 0 (r376 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 5] 0) t
  exact u

private theorem r559 : Row P [0, 0, 0, 2, 2, 2, 2, 5] 1
    ⟨1, 150, 5340,
    0, 41580, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 5] 1 (r386 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 5] 1 (r386 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 5] 1 (r386 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 5] 1 (r386 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 4] 1 (r375 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 2, 2, 5] 0 (r558 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 5] 1) t
  exact u

private theorem r560 : Row P [0, 0, 0, 2, 2, 2, 2, 6] 0
    ⟨0, 1, 108,
    0, 2556, 0,
    11520, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 6] 0 (r388 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 6] 0 (r388 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 6] 0 (r388 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 6] 0 (r388 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 5] 0 (r376 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 6] 0) t
  exact u

private theorem r561 : Row P [0, 0, 0, 1, 2, 2, 2, 2] 5
    ⟨10794105, -35839048, 15236716,
    11679480, -2672028, -2162160,
    138240, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 2, 2] 5 (r378 P)
    (prepend_row 5 [2, 0, 0, 0, 2, 2, 2, 2] 4 (r552 P)
    (prepend_row (-10) [3, 0, 0, 0, 2, 2, 2, 2] 3 (r555 P)
    (prepend_row 10 [4, 0, 0, 0, 2, 2, 2, 2] 2 (r557 P)
    (prepend_row (-5) [5, 0, 0, 0, 2, 2, 2, 2] 1 (r559 P)
    (prepend_row 1 [6, 0, 0, 0, 2, 2, 2, 2] 0 (r560 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r562 : Row P [0, 0, 0, 0, 2, 2, 2, 2] 6
    ⟨92317416, -381202826, 195057608,
    193942980, -45517464, -62135640,
    4092120, -3243240, 2073600,
    1382400, -83160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2] 6 (r391 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2] 6 (r391 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2] 6 (r391 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1] 6 (r391 P)
    (prepend_row 6 [1, 0, 0, 0, 2, 2, 2, 2] 5 (r561 P)
    (prepend_row (-15) [2, 0, 0, 0, 2, 2, 2, 2] 4 (r552 P)
    (prepend_row 20 [3, 0, 0, 0, 2, 2, 2, 2] 3 (r555 P)
    (prepend_row (-15) [4, 0, 0, 0, 2, 2, 2, 2] 2 (r557 P)
    (prepend_row 6 [5, 0, 0, 0, 2, 2, 2, 2] 1 (r559 P)
    (prepend_row (-1) [6, 0, 0, 0, 2, 2, 2, 2] 0 (r560 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2] 6) t
  exact u

private theorem r563 : Row P [0, 0, 1, 2, 2, 2, 3, 3] 1
    ⟨24, 2040, 0,
    11520, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 2, 2, 2, 3, 3] 1 (r380 P)
    (prepend_row 1 [2, 0, 0, 2, 2, 2, 3, 3] 0 (r553 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 3, 3] 1) t
  exact u

private theorem r564 : Row P [0, 0, 0, 2, 2, 2, 3, 3] 2
    ⟨386, 15432, 0,
    50562, 0, 0,
    0, -4158, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 3, 3] 2 (r394 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 3, 3] 2 (r394 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 3, 3] 2 (r394 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 3] 2 (r373 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3, 2] 2 (r373 P)
    (prepend_row 2 [1, 0, 0, 2, 2, 2, 3, 3] 1 (r563 P)
    (prepend_row (-1) [2, 0, 0, 2, 2, 2, 3, 3] 0 (r553 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 3, 3] 2) t
  exact u

private theorem r565 : Row P [0, 0, 1, 2, 2, 2, 3, 4] 0
    ⟨0, 33, 649,
    561, 0, 4158,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 2, 2, 2, 3, 4] 0 (r381 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 3, 4] 0) t
  exact u

private theorem r566 : Row P [0, 0, 0, 2, 2, 2, 3, 4] 1
    ⟨3, 397, 4196,
    3204, 0, 16632,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 3, 4] 1 (r396 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 3, 4] 1 (r396 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 3, 4] 1 (r396 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 4] 1 (r375 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3, 3] 1 (r380 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 2, 3, 4] 0 (r565 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 3, 4] 1) t
  exact u

private theorem r567 : Row P [0, 0, 0, 2, 2, 2, 3, 5] 0
    ⟨0, 4, 187,
    81, 1866, 1278,
    0, 0, 2880,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 3, 5] 0 (r398 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 3, 5] 0 (r398 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 3, 5] 0 (r398 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 5] 0 (r376 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3, 4] 0 (r381 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 3, 5] 0) t
  exact u

private theorem r568 : Row P [0, 0, 0, 1, 2, 2, 2, 3] 4
    ⟨253902, 2746498, 215948,
    -4398282, -22392, 849528,
    0, 162162, -34560,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 2, 3] 4 (r383 P)
    (prepend_row 4 [2, 0, 0, 0, 2, 2, 2, 3] 3 (r555 P)
    (prepend_row (-6) [3, 0, 0, 0, 2, 2, 2, 3] 2 (r564 P)
    (prepend_row 4 [4, 0, 0, 0, 2, 2, 2, 3] 1 (r566 P)
    (prepend_row (-1) [5, 0, 0, 0, 2, 2, 2, 3] 0 (r567 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 3] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r569 : Row P [0, 0, 0, 0, 2, 2, 2, 3] 5
    ⟨2457170, 15242460, 3646434,
    -37931646, -647424, 9502182,
    32310, 3048300, -677430,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 3] 5 (r401 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 3] 5 (r401 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 3] 5 (r401 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2] 5 (r378 P)
    (prepend_row 5 [1, 0, 0, 0, 2, 2, 2, 3] 4 (r568 P)
    (prepend_row (-10) [2, 0, 0, 0, 2, 2, 2, 3] 3 (r555 P)
    (prepend_row 10 [3, 0, 0, 0, 2, 2, 2, 3] 2 (r564 P)
    (prepend_row (-5) [4, 0, 0, 0, 2, 2, 2, 3] 1 (r566 P)
    (prepend_row 1 [5, 0, 0, 0, 2, 2, 2, 3] 0 (r567 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 3] 5) t
  exact u

private theorem r570 : Row P [0, 0, 0, 2, 2, 2, 4, 4] 0
    ⟨0, 6, 178,
    162, 0, 2556,
    0, 0, 0,
    2880, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 4, 4] 0 (r403 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 4, 4] 0 (r403 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 4, 4] 0 (r403 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3, 4] 0 (r381 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 4, 3] 0 (r381 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 4, 4] 0) t
  exact u

private theorem r571 : Row P [0, 0, 0, 1, 2, 2, 2, 4] 3
    ⟨2795, 121929, 1451292,
    -123012, 0, -617976,
    0, 0, 0,
    34560, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 2, 4] 3 (r385 P)
    (prepend_row 3 [2, 0, 0, 0, 2, 2, 2, 4] 2 (r557 P)
    (prepend_row (-3) [3, 0, 0, 0, 2, 2, 2, 4] 1 (r566 P)
    (prepend_row 1 [4, 0, 0, 0, 2, 2, 2, 4] 0 (r570 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 4] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r572 : Row P [0, 0, 0, 0, 2, 2, 2, 4] 4
    ⟨34770, 931240, 9071447,
    -1463004, -3681, -5594778,
    0, 58482, -13770,
    539190, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 4] 4 (r406 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 4] 4 (r406 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 4] 4 (r406 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3] 4 (r383 P)
    (prepend_row 4 [1, 0, 0, 0, 2, 2, 2, 4] 3 (r571 P)
    (prepend_row (-6) [2, 0, 0, 0, 2, 2, 2, 4] 2 (r557 P)
    (prepend_row 4 [3, 0, 0, 0, 2, 2, 2, 4] 1 (r566 P)
    (prepend_row (-1) [4, 0, 0, 0, 2, 2, 2, 4] 0 (r570 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 4] 4) t
  exact u

private theorem r573 : Row P [0, 0, 0, 1, 2, 2, 2, 5] 2
    ⟨13, 1902, 67176,
    -972, 518148, -15336,
    0, 0, -34560,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 2, 5] 2 (r387 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 2, 2, 5] 1 (r559 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 2, 2, 5] 0 (r567 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 5] 2) t
  exact u

private theorem r574 : Row P [0, 0, 0, 0, 2, 2, 2, 5] 3
    ⟨274, 19303, 476681,
    -20934, 2853477, -225342,
    0, 0, -400950,
    13770, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 5] 3 (r408 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 5] 3 (r408 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 5] 3 (r408 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 4] 3 (r385 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 2, 2, 5] 2 (r573 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 2, 2, 5] 1 (r559 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 2, 2, 5] 0 (r567 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 5] 3) t
  exact u

private theorem r575 : Row P [0, 0, 0, 1, 2, 2, 2, 6] 1
    ⟨0, 12, 1296,
    0, 30672, 0,
    138240, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 2, 6] 1 (r389 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 2, 6] 0 (r560 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 6] 1) t
  exact u

private theorem r576 : Row P [0, 0, 0, 0, 2, 2, 2, 6] 2
    ⟨1, 205, 11426,
    -114, 186624, -2862,
    658890, 0, -13770,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 6] 2 (r410 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 6] 2 (r410 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 6] 2 (r410 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 5] 2 (r387 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 2, 6] 1 (r575 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 2, 6] 0 (r560 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 6] 2) t
  exact u

private theorem r577 : Row P [0, 0, 0, 1, 2, 2, 2, 7] 0
    ⟨0, 0, 11,
    0, 792, 0,
    10890, 0, 0,
    0, 20790⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 2, 7] 0 (r390 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 7] 0) t
  exact u

private theorem r578 : Row P [0, 0, 0, 0, 2, 2, 2, 7] 1
    ⟨0, 1, 152,
    0, 5724, 0,
    55080, 0, 0,
    0, 83160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 7] 1 (r412 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 7] 1 (r412 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 7] 1 (r412 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 6] 1 (r389 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 2, 7] 0 (r577 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 7] 1) t
  exact u

private theorem r579 : Row P [0, 0, 0, 0, 2, 2, 2, 8] 0
    ⟨0, 0, 1,
    0, 102, 0,
    2250, 0, 0,
    0, 9270⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 8] 0 (r414 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 8] 0 (r414 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 8] 0 (r414 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 7] 0 (r390 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r580 : Row P [0, 0, 0, 0, 1, 2, 2, 2] 7
    ⟨1454824014, -8006381096, 4888647083,
    6503743008, -1457065863, -3007157076,
    189406890, -311884020, 193188240,
    129209850, -7456320⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 2, 2] 7 (r392 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 2, 2, 2] 6 (r562 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 2, 2, 2] 5 (r569 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 2, 2, 2] 4 (r572 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 2, 2, 2] 3 (r574 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 2, 2, 2] 2 (r576 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 2, 2, 2] 1 (r578 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 2, 2, 2] 0 (r579 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r581 : Row P [0, 0, 0, 0, 0, 2, 2, 2] 8
    ⟨12797767892, -79350053796, 53168418677,
    77816650800, -17854812585, -42471667980,
    2744201970, -5508707400, 3530811060,
    2369249820, -140703120⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2] 8 (r417 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2] 8 (r417 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1] 8 (r417 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 2, 2, 2] 7 (r580 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 2, 2, 2] 6 (r562 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 2, 2, 2] 5 (r569 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 2, 2, 2] 4 (r572 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 2, 2, 2] 3 (r574 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 2, 2, 2] 2 (r576 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 2, 2, 2] 1 (r578 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 2, 2, 2] 0 (r579 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2] 8) t
  exact u

private theorem r582 : Row P [0, 0, 1, 2, 2, 3, 3, 3] 0
    ⟨0, 66, 0,
    1386, 0, 0,
    0, 1386, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 2, 2, 3, 3, 3] 0 (r393 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 3, 3, 3] 0) t
  exact u

private theorem r583 : Row P [0, 0, 0, 2, 2, 3, 3, 3] 1
    ⟨6, 708, 0,
    7038, 0, 0,
    0, 4158, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 3, 3, 3] 1 (r419 P)
    (prepend_row 1 [0, 0, 2, 1, 3, 3, 3] 1 (r419 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3, 3] 1 (r380 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 2, 3] 1 (r380 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 3, 2] 1 (r380 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 3, 3, 3] 0 (r582 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 3, 3, 3] 1) t
  exact u

private theorem r584 : Row P [0, 0, 0, 2, 2, 3, 3, 4] 0
    ⟨0, 12, 158,
    328, 0, 1636,
    0, 426, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 3, 3, 4] 0 (r421 P)
    (prepend_row 1 [0, 0, 2, 1, 3, 3, 4] 0 (r421 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3, 4] 0 (r381 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 2, 4] 0 (r381 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 3, 3] 0 (r393 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 2, 3, 3, 4] 0) t
  exact u

private theorem r585 : Row P [0, 0, 0, 1, 2, 2, 3, 3] 3
    ⟨5254, 198492, 1896,
    535854, 0, 19632,
    0, -157050, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 3, 3] 3 (r395 P)
    (prepend_row 3 [2, 0, 0, 0, 2, 2, 3, 3] 2 (r564 P)
    (prepend_row (-3) [3, 0, 0, 0, 2, 2, 3, 3] 1 (r583 P)
    (prepend_row 1 [4, 0, 0, 0, 2, 2, 3, 3] 0 (r584 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 3, 3] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r586 : Row P [0, 0, 0, 0, 2, 2, 3, 3] 4
    ⟨62312, 1402824, 55656,
    1835500, -5756, 361368,
    0, -1113930, -12360,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 3] 4 (r424 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 3] 4 (r424 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3] 4 (r383 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 2] 4 (r383 P)
    (prepend_row 4 [1, 0, 0, 0, 2, 2, 3, 3] 3 (r585 P)
    (prepend_row (-6) [2, 0, 0, 0, 2, 2, 3, 3] 2 (r564 P)
    (prepend_row 4 [3, 0, 0, 0, 2, 2, 3, 3] 1 (r583 P)
    (prepend_row (-1) [4, 0, 0, 0, 2, 2, 3, 3] 0 (r584 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 3] 4) t
  exact u

private theorem r587 : Row P [0, 0, 0, 1, 2, 2, 3, 4] 2
    ⟨39, 5017, 52652,
    37716, 0, 196584,
    0, -5112, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 3, 4] 2 (r397 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 2, 3, 4] 1 (r566 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 2, 3, 4] 0 (r584 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 3, 4] 2) t
  exact u

private theorem r588 : Row P [0, 0, 0, 0, 2, 2, 3, 4] 3
    ⟨759, 45983, 346326,
    191180, 0, 814872,
    0, -56574, 0,
    6180, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 4] 3 (r427 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 4] 3 (r427 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 4] 3 (r385 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3] 3 (r395 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 2, 3, 4] 2 (r587 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 2, 3, 4] 1 (r566 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 2, 3, 4] 0 (r584 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 4] 3) t
  exact u

private theorem r589 : Row P [0, 0, 0, 1, 2, 2, 3, 5] 1
    ⟨0, 48, 2244,
    972, 22392, 15336,
    0, 0, 34560,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 3, 5] 1 (r399 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 3, 5] 0 (r567 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 3, 5] 1) t
  exact u

private theorem r590 : Row P [0, 0, 0, 0, 2, 2, 3, 5] 2
    ⟨4, 719, 17848,
    6448, 125392, 70704,
    0, -954, 125880,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 5] 2 (r429 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 5] 2 (r429 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 5] 2 (r387 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 4] 2 (r397 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 3, 5] 1 (r589 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 3, 5] 0 (r567 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 5] 2) t
  exact u

private theorem r591 : Row P [0, 0, 0, 1, 2, 2, 3, 6] 0
    ⟨0, 0, 33,
    11, 1298, 528,
    6930, 0, 3630,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 3, 6] 0 (r400 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 3, 6] 0) t
  exact u

private theorem r592 : Row P [0, 0, 0, 0, 2, 2, 3, 6] 1
    ⟨0, 5, 394,
    114, 8316, 2862,
    32310, 0, 13770,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 6] 1 (r431 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 6] 1 (r431 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 6] 1 (r389 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 5] 1 (r399 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 3, 6] 0 (r591 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 6] 1) t
  exact u

private theorem r593 : Row P [0, 0, 0, 0, 2, 2, 3, 7] 0
    ⟨0, 0, 4,
    1, 250, 68,
    2840, 0, 750,
    0, 4090⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 7] 0 (r433 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 7] 0 (r433 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 7] 0 (r390 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 6] 0 (r400 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 7] 0) t
  exact u

private theorem r594 : Row P [0, 0, 0, 0, 1, 2, 2, 3] 6
    ⟨37508220, 166812360, 100908824,
    -749268640, -25773012, 233510460,
    2486100, 122560830, -25555140,
    803400, -49080⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 2, 3] 6 (r402 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 2, 2, 3] 5 (r569 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 2, 2, 3] 4 (r586 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 2, 2, 3] 3 (r588 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 2, 2, 3] 2 (r590 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 2, 2, 3] 1 (r592 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 2, 2, 3] 0 (r593 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r595 : Row P [0, 0, 0, 0, 0, 2, 2, 3] 7
    ⟨355486320, 565411602, 1230898870,
    -5539005667, -369090695, 1795624830,
    46294680, 1212262380, -244554510,
    25287150, -1588440⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3] 7 (r436 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3] 7 (r436 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2] 7 (r392 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 2, 2, 3] 6 (r594 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 2, 2, 3] 5 (r569 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 2, 2, 3] 4 (r586 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 2, 2, 3] 3 (r588 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 2, 2, 3] 2 (r590 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 2, 2, 3] 1 (r592 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 2, 2, 3] 0 (r593 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3] 7) t
  exact u

private theorem r596 : Row P [0, 0, 0, 1, 2, 2, 4, 4] 1
    ⟨0, 72, 2136,
    1944, 0, 30672,
    0, 0, 0,
    34560, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 4, 4] 1 (r404 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 4, 4] 0 (r570 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 4, 4] 1) t
  exact u

private theorem r597 : Row P [0, 0, 0, 0, 2, 2, 4, 4] 2
    ⟨6, 1052, 16310,
    13102, 0, 145680,
    0, -1908, 0,
    132060, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 4, 4] 2 (r438 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 4, 4] 2 (r438 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 4] 2 (r397 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 4, 3] 2 (r397 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 4, 4] 1 (r596 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 4, 4] 0 (r570 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 4, 4] 2) t
  exact u

private theorem r598 : Row P [0, 0, 0, 1, 2, 2, 4, 5] 0
    ⟨0, 0, 44,
    33, 605, 1584,
    0, 0, 3630,
    3630, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 2, 4, 5] 0 (r405 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 4, 5] 0) t
  exact u

private theorem r599 : Row P [0, 0, 0, 0, 2, 2, 4, 5] 1
    ⟨0, 10, 497,
    342, 3681, 8586,
    0, 0, 13770,
    13770, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 4, 5] 1 (r440 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 4, 5] 1 (r440 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 5] 1 (r399 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 4, 4] 1 (r404 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 4, 5] 0 (r598 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 4, 5] 1) t
  exact u

private theorem r600 : Row P [0, 0, 0, 0, 2, 2, 4, 6] 0
    ⟨0, 0, 7,
    4, 233, 272,
    1170, 0, 1500,
    750, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 4, 6] 0 (r442 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 4, 6] 0 (r442 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 6] 0 (r400 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 4, 5] 0 (r405 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 4, 6] 0) t
  exact u

private theorem r601 : Row P [0, 0, 0, 0, 1, 2, 2, 4] 5
    ⟨515790, 12496220, 127656839,
    -32752742, -236469, -122865306,
    14040, 3845700, -877050,
    17664150, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 2, 4] 5 (r407 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 2, 2, 4] 4 (r572 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 2, 2, 4] 3 (r588 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 2, 2, 4] 2 (r597 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 2, 2, 4] 1 (r599 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 2, 2, 4] 0 (r600 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 4] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r602 : Row P [0, 0, 0, 0, 0, 2, 2, 4] 6
    ⟨5665530, 89685375, 855758332,
    -298624565, -4511430, -928390500,
    440040, 49710150, -11620440,
    159086460, -7500⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 4] 6 (r445 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 4] 6 (r445 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3] 6 (r402 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 2, 2, 4] 5 (r601 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 2, 2, 4] 4 (r572 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 2, 2, 4] 3 (r588 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 2, 2, 4] 2 (r597 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 2, 2, 4] 1 (r599 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 2, 2, 4] 0 (r600 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 4] 6) t
  exact u

private theorem r603 : Row P [0, 0, 0, 0, 2, 2, 5, 5] 0
    ⟨0, 0, 8,
    6, 150, 408,
    0, 0, 1500,
    1500, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 5, 5] 0 (r447 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 5, 5] 0 (r447 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 4, 5] 0 (r405 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 5, 4] 0 (r405 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 5, 5] 0) t
  exact u

private theorem r604 : Row P [0, 0, 0, 0, 1, 2, 2, 5] 4
    ⟨3954, 261874, 6472436,
    -552900, 38046264, -5824800,
    0, 37206, -10432080,
    698040, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 2, 5] 4 (r409 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 2, 2, 5] 3 (r574 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 2, 2, 5] 2 (r590 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 2, 2, 5] 1 (r599 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 2, 2, 5] 0 (r603 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 5] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r605 : Row P [0, 0, 0, 0, 0, 2, 2, 5] 5
    ⟨56300, 2325840, 46705015,
    -6294540, 226631333, -51181740,
    1962, 797400, -77721960,
    7779030, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 5] 5 (r450 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 5] 5 (r450 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4] 5 (r407 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 2, 2, 5] 4 (r604 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 2, 2, 5] 3 (r574 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 2, 2, 5] 2 (r590 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 2, 2, 5] 1 (r599 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 2, 2, 5] 0 (r603 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 5] 5) t
  exact u

private theorem r606 : Row P [0, 0, 0, 0, 1, 2, 2, 6] 3
    ⟨14, 2745, 150198,
    -4398, 2407632, -108354,
    8430750, 0, -519030,
    9000, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 2, 6] 3 (r411 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 2, 6] 2 (r576 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 2, 6] 1 (r592 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 2, 6] 0 (r600 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 6] 3) t
  exact u

private theorem r607 : Row P [0, 0, 0, 0, 0, 2, 2, 6] 4
    ⟨340, 32046, 1229457,
    -72466, 15243227, -1216440,
    44440578, 5310, -4588980,
    158850, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 6] 4 (r452 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 6] 4 (r452 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 5] 4 (r409 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 2, 6] 3 (r606 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 2, 6] 2 (r576 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 2, 6] 1 (r592 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 2, 6] 0 (r600 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 6] 4) t
  exact u

private theorem r608 : Row P [0, 0, 0, 0, 1, 2, 2, 7] 2
    ⟨0, 13, 1928,
    -12, 71412, -816,
    681960, 0, -9000,
    0, 1032000⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 2, 7] 2 (r413 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 2, 7] 1 (r578 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 2, 7] 0 (r593 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 7] 2) t
  exact u

private theorem r609 : Row P [0, 0, 0, 0, 0, 2, 2, 7] 3
    ⟨1, 257, 19641,
    -445, 498495, -15480,
    3709050, 0, -118080,
    1410, 4721700⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 7] 3 (r454 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 7] 3 (r454 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 6] 3 (r411 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 2, 7] 2 (r608 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 2, 7] 1 (r578 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 2, 7] 0 (r593 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 7] 3) t
  exact u

private theorem r610 : Row P [0, 0, 0, 0, 1, 2, 2, 8] 1
    ⟨0, 0, 12,
    0, 1224, 0,
    27000, 0, 0,
    0, 111240⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 2, 8] 1 (r415 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 2, 8] 0 (r579 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 8] 1) t
  exact u

private theorem r611 : Row P [0, 0, 0, 0, 0, 2, 2, 8] 2
    ⟨0, 1, 195,
    -1, 10180, -90,
    155130, 0, -1410,
    0, 503760⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 8] 2 (r456 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 8] 2 (r456 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 7] 2 (r413 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 2, 8] 1 (r610 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 2, 8] 0 (r579 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 8] 2) t
  exact u

private theorem r612 : Row P [0, 0, 0, 0, 1, 2, 2, 9] 0
    ⟨0, 0, 0,
    0, 11, 0,
    660, 0, 0,
    0, 6270⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 2, 9] 0 (r416 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 9] 0) t
  exact u

private theorem r613 : Row P [0, 0, 0, 0, 0, 2, 2, 9] 1
    ⟨0, 0, 1,
    0, 135, 0,
    4230, 0, 0,
    0, 28080⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 9] 1 (r458 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 9] 1 (r458 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 8] 1 (r415 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 9] 0 (r612 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 9] 1) t
  exact u

private theorem r614 : Row P [0, 0, 0, 0, 0, 2, 2, 10] 0
    ⟨0, 0, 0,
    0, 1, 0,
    80, 0, 0,
    0, 1090⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 10] 0 (r460 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 10] 0 (r460 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 9] 0 (r416 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r615 : Row P [0, 0, 0, 0, 0, 1, 2, 2] 9
    ⟨214054471260, -1623652687188, 1212626970429,
    2130714819528, -467945461437, -1399122188640,
    86589917214, -241595217360, 150025907160,
    100980584460, -5754643080⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 2] 9 (r418 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 2, 2] 8 (r581 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 2, 2] 7 (r595 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 2, 2] 6 (r602 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 2, 2] 5 (r605 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 2, 2] 4 (r607 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 2, 2] 3 (r609 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 2, 2] 2 (r611 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 2, 2] 1 (r613 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 2, 2] 0 (r614 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r616 : Row P [0, 0, 0, 0, 0, 0, 2, 2] 10
    ⟨1936654665660, -15768711575415, 12436976148340,
    22793584427595, -5113190533360, -16195028421330,
    1023831184110, -3009746413800, 1922326658910,
    1298079628920, -75603621660⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2] 10 (r463 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1] 10 (r463 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 2, 2] 9 (r615 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 2, 2] 8 (r581 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 2, 2] 7 (r595 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 2, 2] 6 (r602 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 2, 2] 5 (r605 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 2, 2] 4 (r607 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 2, 2] 3 (r609 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 2, 2] 2 (r611 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 2, 2] 1 (r613 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 2, 2] 0 (r614 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2] 10) t
  exact u

private theorem r617 : Row P [0, 0, 0, 2, 3, 3, 3, 3] 0
    ⟨0, 24, 0,
    624, 0, 0,
    0, 784, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 3, 3, 3, 3] 0 (r465 P)
    (prepend_row 1 [0, 0, 2, 2, 3, 3, 3] 0 (r393 P)
    (prepend_row 1 [0, 0, 2, 3, 2, 3, 3] 0 (r393 P)
    (prepend_row 1 [0, 0, 2, 3, 3, 2, 3] 0 (r393 P)
    (prepend_row 1 [0, 0, 2, 3, 3, 3, 2] 0 (r393 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 2, 3, 3, 3, 3] 0) t
  exact u

private theorem r618 : Row P [0, 0, 0, 1, 2, 3, 3, 3] 2
    ⟨78, 8916, 0,
    84006, 0, 0,
    0, 44646, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 3, 3, 3] 2 (r420 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 3, 3, 3] 1 (r583 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 3, 3, 3] 0 (r617 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 3, 3] 2) t
  exact u

private theorem r619 : Row P [0, 0, 0, 0, 2, 3, 3, 3] 3
    ⟨1416, 75072, 540,
    411297, 0, 6360,
    0, 112737, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 3, 3] 3 (r468 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3] 3 (r395 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 2, 3] 3 (r395 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 2] 3 (r395 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 3, 3, 3] 2 (r618 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 3, 3, 3] 1 (r583 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 3, 3, 3] 0 (r617 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 3, 3] 3) t
  exact u

private theorem r620 : Row P [0, 0, 0, 1, 2, 3, 3, 4] 1
    ⟨0, 144, 1896,
    3936, 0, 19632,
    0, 5112, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 3, 3, 4] 1 (r422 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 3, 3, 4] 0 (r584 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 3, 4] 1) t
  exact u

private theorem r621 : Row P [0, 0, 0, 0, 2, 3, 3, 4] 2
    ⟨12, 1874, 13540,
    23349, 0, 85800,
    0, 16629, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 3, 4] 2 (r470 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 4] 2 (r397 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 2, 4] 2 (r397 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 3] 2 (r420 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 3, 3, 4] 1 (r620 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 3, 3, 4] 0 (r584 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 3, 4] 2) t
  exact u

private theorem r622 : Row P [0, 0, 0, 1, 2, 3, 3, 5] 0
    ⟨0, 0, 66,
    77, 1012, 1540,
    0, 264, 3300,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 3, 3, 5] 0 (r423 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 3, 5] 0) t
  exact u

private theorem r623 : Row P [0, 0, 0, 0, 2, 3, 3, 5] 1
    ⟨0, 20, 664,
    644, 5756, 7272,
    0, 954, 12360,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 3, 5] 1 (r472 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 5] 1 (r399 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 2, 5] 1 (r399 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 4] 1 (r422 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 3, 3, 5] 0 (r622 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 3, 5] 1) t
  exact u

private theorem r624 : Row P [0, 0, 0, 0, 2, 3, 3, 6] 0
    ⟨0, 0, 12,
    9, 388, 296,
    1640, 34, 1340,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 3, 6] 0 (r474 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 6] 0 (r400 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 2, 6] 0 (r400 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 5] 0 (r423 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 3, 6] 0) t
  exact u

private theorem r625 : Row P [0, 0, 0, 0, 1, 2, 3, 3] 5
    ⟨921440, 18532740, 1857984,
    8901038, -369484, 11606472,
    19680, -22693212, -787320,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 3, 3] 5 (r425 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 2, 3, 3] 4 (r586 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 2, 3, 3] 3 (r619 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 2, 3, 3] 2 (r621 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 2, 3, 3] 1 (r623 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 2, 3, 3] 0 (r624 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 3] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r626 : Row P [0, 0, 0, 0, 0, 2, 3, 3] 6
    ⟨9750020, 122766700, 26834320,
    -68538898, -6803820, 113031080,
    614800, -125301420, -10230960,
    159600, -10600⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3] 6 (r477 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3] 6 (r402 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2] 6 (r402 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 2, 3, 3] 5 (r625 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 2, 3, 3] 4 (r586 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 2, 3, 3] 3 (r619 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 2, 3, 3] 2 (r621 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 2, 3, 3] 1 (r623 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 2, 3, 3] 0 (r624 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3] 6) t
  exact u

private theorem r627 : Row P [0, 0, 0, 1, 2, 3, 4, 4] 0
    ⟨0, 0, 66,
    132, 0, 2222,
    0, 528, 0,
    1650, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 2, 3, 4, 4] 0 (r426 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 4, 4] 0) t
  exact u

private theorem r628 : Row P [0, 0, 0, 0, 2, 3, 4, 4] 1
    ⟨0, 30, 626,
    1082, 0, 10272,
    0, 1908, 0,
    6180, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 4, 4] 1 (r479 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 4, 4] 1 (r404 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 4] 1 (r422 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 4, 3] 1 (r422 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 3, 4, 4] 0 (r627 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 4, 4] 1) t
  exact u

private theorem r629 : Row P [0, 0, 0, 0, 2, 3, 4, 5] 0
    ⟨0, 0, 16,
    22, 177, 616,
    0, 102, 880,
    670, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 4, 5] 0 (r481 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 4, 5] 0 (r405 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 5] 0 (r423 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 4, 4] 0 (r426 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 4, 5] 0) t
  exact u

private theorem r630 : Row P [0, 0, 0, 0, 1, 2, 3, 4] 4
    ⟨10917, 617769, 4689800,
    1996859, -2124, 9249552,
    0, -1427769, -10560,
    313320, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 3, 4] 4 (r428 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 2, 3, 4] 3 (r588 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 2, 3, 4] 2 (r621 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 2, 3, 4] 1 (r628 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 2, 3, 4] 0 (r629 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 4] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r631 : Row P [0, 0, 0, 0, 0, 2, 3, 4] 5
    ⟨145850, 5036050, 32062880,
    7431755, -67495, 37486467,
    3525, -9569370, -231375,
    3454710, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 4] 5 (r484 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4] 5 (r407 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3] 5 (r425 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 2, 3, 4] 4 (r630 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 2, 3, 4] 3 (r588 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 2, 3, 4] 2 (r621 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 2, 3, 4] 1 (r628 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 2, 3, 4] 0 (r629 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 4] 5) t
  exact u

private theorem r632 : Row P [0, 0, 0, 0, 1, 2, 3, 5] 3
    ⟨56, 9566, 233464,
    74436, 1613712, 815448,
    0, -35982, 1463880,
    8040, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 3, 5] 3 (r430 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 3, 5] 2 (r590 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 3, 5] 1 (r623 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 3, 5] 0 (r629 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 5] 3) t
  exact u

private theorem r633 : Row P [0, 0, 0, 0, 0, 2, 3, 5] 4
    ⟨1241, 100443, 1770604,
    398549, 9618808, 3615144,
    0, -296829, 5454048,
    140400, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 5] 4 (r487 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 5] 4 (r409 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 4] 4 (r428 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 3, 5] 3 (r632 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 3, 5] 2 (r590 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 3, 5] 1 (r623 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 3, 5] 0 (r629 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 5] 4) t
  exact u

private theorem r634 : Row P [0, 0, 0, 0, 1, 2, 3, 6] 2
    ⟨0, 65, 4978,
    1374, 103452, 33654,
    400350, -408, 162930,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 3, 6] 2 (r432 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 3, 6] 1 (r592 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 3, 6] 0 (r624 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 6] 2) t
  exact u

private theorem r635 : Row P [0, 0, 0, 0, 0, 2, 3, 6] 3
    ⟨5, 1119, 45635,
    9791, 664350, 167937,
    2062905, -5130, 642975,
    1860, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 6] 3 (r489 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 6] 3 (r411 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 5] 3 (r430 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 3, 6] 2 (r634 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 3, 6] 1 (r592 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 3, 6] 0 (r624 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 6] 3) t
  exact u

private theorem r636 : Row P [0, 0, 0, 0, 1, 2, 3, 7] 1
    ⟨0, 0, 48,
    12, 3000, 816,
    34080, 0, 9000,
    0, 49080⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 3, 7] 1 (r434 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 3, 7] 0 (r593 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 7] 1) t
  exact u

private theorem r637 : Row P [0, 0, 0, 0, 0, 2, 3, 7] 2
    ⟨0, 6, 670,
    139, 22020, 4790,
    180550, -45, 37050,
    0, 219800⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 7] 2 (r491 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 7] 2 (r413 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 6] 2 (r432 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 3, 7] 1 (r636 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 3, 7] 0 (r593 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 7] 2) t
  exact u

private theorem r638 : Row P [0, 0, 0, 0, 1, 2, 3, 8] 0
    ⟨0, 0, 0,
    0, 44, 11,
    1430, 0, 330,
    0, 5500⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 3, 8] 0 (r435 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 8] 0) t
  exact u

private theorem r639 : Row P [0, 0, 0, 0, 0, 2, 3, 8] 1
    ⟨0, 0, 5,
    1, 440, 90,
    7950, 0, 1410,
    0, 24360⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 8] 1 (r493 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 8] 1 (r415 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 7] 1 (r434 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 3, 8] 0 (r638 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 8] 1) t
  exact u

private theorem r640 : Row P [0, 0, 0, 0, 0, 2, 3, 9] 0
    ⟨0, 0, 0,
    0, 5, 1,
    230, 0, 40,
    0, 1410⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 9] 0 (r495 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 9] 0 (r416 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 8] 0 (r435 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r641 : Row P [0, 0, 0, 0, 0, 1, 2, 3] 8
    ⟨5771784480, -747546352, 28985848600,
    -96088667578, -10406938300, 31435161124,
    1679708240, 33576031650, -5846205960,
    1392137880, -83941880⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 3] 8 (r437 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 2, 3] 7 (r595 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 2, 3] 6 (r626 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 2, 3] 5 (r631 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 2, 3] 4 (r633 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 2, 3] 3 (r635 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 2, 3] 2 (r637 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 2, 3] 1 (r639 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 2, 3] 0 (r640 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r642 : Row P [0, 0, 0, 0, 0, 0, 2, 3] 9
    ⟨54662358996, -110489022084, 315079293018,
    -631483138287, -121993018059, 162735524269,
    21866911811, 279996128292, -41147595525,
    21050841420, -1296108560⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3] 9 (r498 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2] 9 (r418 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 2, 3] 8 (r641 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 2, 3] 7 (r595 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 2, 3] 6 (r626 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 2, 3] 5 (r631 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 2, 3] 4 (r633 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 2, 3] 3 (r635 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 2, 3] 2 (r637 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 2, 3] 1 (r639 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 2, 3] 0 (r640 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3] 9) t
  exact u

private theorem r643 : Row P [0, 0, 0, 0, 2, 4, 4, 4] 0
    ⟨0, 0, 18,
    36, 0, 786,
    0, 204, 0,
    630, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 4, 4, 4] 0 (r500 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 4, 4] 0 (r426 P)
    (prepend_row 1 [0, 0, 0, 2, 4, 3, 4] 0 (r426 P)
    (prepend_row 1 [0, 0, 0, 2, 4, 4, 3] 0 (r426 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 2, 4, 4, 4] 0) t
  exact u

private theorem r644 : Row P [0, 0, 0, 0, 1, 2, 4, 4] 3
    ⟨84, 13978, 212906,
    156810, 0, 1792152,
    0, -71964, 0,
    1701900, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 4, 4] 3 (r439 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 4, 4] 2 (r597 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 4, 4] 1 (r628 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 4, 4] 0 (r643 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 4, 4] 3) t
  exact u

private theorem r645 : Row P [0, 0, 0, 0, 0, 2, 4, 4] 4
    ⟨1830, 143430, 1561390,
    920350, -420, 8953578,
    0, -601110, -2310,
    7581174, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 4, 4] 4 (r503 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 4] 4 (r428 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 3] 4 (r428 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 4, 4] 3 (r644 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 4, 4] 2 (r597 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 4, 4] 1 (r628 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 4, 4] 0 (r643 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 4, 4] 4) t
  exact u

private theorem r646 : Row P [0, 0, 0, 0, 1, 2, 4, 5] 2
    ⟨0, 130, 6269,
    4182, 45729, 104226,
    0, -1224, 168450,
    170970, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 4, 5] 2 (r441 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 4, 5] 1 (r599 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 4, 5] 0 (r629 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 4, 5] 2) t
  exact u

private theorem r647 : Row P [0, 0, 0, 0, 0, 2, 4, 5] 3
    ⟨10, 2161, 54829,
    31352, 281925, 560160,
    0, -15390, 714840,
    748776, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 4, 5] 3 (r505 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 5] 3 (r430 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 4] 3 (r439 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 4, 5] 2 (r646 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 4, 5] 1 (r599 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 4, 5] 0 (r629 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 4, 5] 3) t
  exact u

private theorem r648 : Row P [0, 0, 0, 0, 1, 2, 4, 6] 1
    ⟨0, 0, 84,
    48, 2796, 3264,
    14040, 0, 18000,
    9000, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 4, 6] 1 (r443 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 4, 6] 0 (r600 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 4, 6] 1) t
  exact u

private theorem r649 : Row P [0, 0, 0, 0, 0, 2, 4, 6] 2
    ⟨0, 15, 1108,
    565, 19455, 19803,
    70905, -180, 76665,
    38910, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 4, 6] 2 (r507 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 6] 2 (r432 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 5] 2 (r441 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 4, 6] 1 (r648 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 4, 6] 0 (r600 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 4, 6] 2) t
  exact u

private theorem r650 : Row P [0, 0, 0, 0, 1, 2, 4, 7] 0
    ⟨0, 0, 0,
    0, 66, 55,
    1265, 0, 990,
    330, 1705⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 4, 7] 0 (r444 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 4, 7] 0) t
  exact u

private theorem r651 : Row P [0, 0, 0, 0, 0, 2, 4, 7] 1
    ⟨0, 0, 11,
    5, 615, 450,
    6540, 0, 4230,
    1410, 7500⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 4, 7] 1 (r509 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 7] 1 (r434 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 6] 1 (r443 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 4, 7] 0 (r650 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 4, 7] 1) t
  exact u

private theorem r652 : Row P [0, 0, 0, 0, 0, 2, 4, 8] 0
    ⟨0, 0, 0,
    0, 10, 6,
    305, 0, 160,
    40, 865⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 4, 8] 0 (r511 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 8] 0 (r435 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 7] 0 (r444 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 4, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r653 : Row P [0, 0, 0, 0, 0, 1, 2, 4] 7
    ⟨89654040, 1204338135, 12912681306,
    -5845624890, -143734695, -18320826249,
    20328615, 1610986860, -357831675,
    3895428240, -672120⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 4] 7 (r446 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 2, 4] 6 (r602 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 2, 4] 5 (r631 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 2, 4] 4 (r645 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 2, 4] 3 (r647 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 2, 4] 2 (r649 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 2, 4] 1 (r651 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 2, 4] 0 (r652 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 4] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r654 : Row P [0, 0, 0, 0, 0, 0, 2, 4] 8
    ⟨931400610, 7959697872, 92770265128,
    -48817469436, -1896509035, -136162392375,
    307607255, 15515387790, -3441841215,
    31631765937, -13590320⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4] 8 (r514 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3] 8 (r437 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 2, 4] 7 (r653 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 2, 4] 6 (r602 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 2, 4] 5 (r631 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 2, 4] 4 (r645 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 2, 4] 3 (r647 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 2, 4] 2 (r649 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 2, 4] 1 (r651 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 2, 4] 0 (r652 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4] 8) t
  exact u

private theorem r655 : Row P [0, 0, 0, 0, 1, 2, 5, 5] 1
    ⟨0, 0, 96,
    72, 1800, 4896,
    0, 0, 18000,
    18000, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 5, 5] 1 (r448 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 5, 5] 0 (r603 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 5, 5] 1) t
  exact u

private theorem r656 : Row P [0, 0, 0, 0, 0, 2, 5, 5] 2
    ⟨0, 20, 1242,
    850, 12170, 29868,
    0, -270, 77268,
    77820, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 5, 5] 2 (r516 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 5] 2 (r441 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 5, 4] 2 (r441 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 5, 5] 1 (r655 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 5, 5] 0 (r603 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 5, 5] 2) t
  exact u

private theorem r657 : Row P [0, 0, 0, 0, 1, 2, 5, 6] 0
    ⟨0, 0, 0,
    0, 55, 110,
    396, 0, 1320,
    990, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 2, 5, 6] 0 (r449 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 5, 6] 0) t
  exact u

private theorem r658 : Row P [0, 0, 0, 0, 0, 2, 5, 6] 1
    ⟨0, 0, 15,
    10, 493, 900,
    1962, 0, 5640,
    4230, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 5, 6] 1 (r518 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 6] 1 (r443 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 5, 5] 1 (r448 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 5, 6] 0 (r657 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 5, 6] 1) t
  exact u

private theorem r659 : Row P [0, 0, 0, 0, 0, 2, 5, 7] 0
    ⟨0, 0, 0,
    0, 11, 15,
    191, 0, 280,
    160, 205⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 5, 7] 0 (r520 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 7] 0 (r444 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 5, 6] 0 (r449 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 5, 7] 0) t
  exact u

private theorem r660 : Row P [0, 0, 0, 0, 0, 1, 2, 5] 6
    ⟨871530, 32786700, 677016410,
    -130935490, 3214575042, -1054007640,
    150744, 32366880, -1619445300,
    210285000, -2460⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 5] 6 (r451 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 2, 5] 5 (r605 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 2, 5] 4 (r633 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 2, 5] 3 (r647 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 2, 5] 2 (r656 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 2, 5] 1 (r658 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 2, 5] 0 (r659 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 5] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r661 : Row P [0, 0, 0, 0, 0, 0, 2, 5] 7
    ⟨10540299, 270485985, 5043255308,
    -1249660125, 20536652836, -8406709458,
    2938233, 362747700, -11404511040,
    1839914205, -85584⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 5] 7 (r523 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4] 7 (r446 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 2, 5] 6 (r660 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 2, 5] 5 (r605 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 2, 5] 4 (r633 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 2, 5] 3 (r647 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 2, 5] 2 (r656 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 2, 5] 1 (r658 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 2, 5] 0 (r659 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 5] 7) t
  exact u

private theorem r662 : Row P [0, 0, 0, 0, 0, 2, 6, 6] 0
    ⟨0, 0, 0,
    0, 10, 20,
    92, 0, 320,
    240, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 6, 6] 0 (r525 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 5, 6] 0 (r449 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 6, 5] 0 (r449 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 6, 6] 0) t
  exact u

private theorem r663 : Row P [0, 0, 0, 0, 0, 1, 2, 6] 5
    ⟨5170, 453450, 17290495,
    -1645720, 209471275, -27070470,
    604946124, 348300, -102590310,
    5193930, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 6] 5 (r453 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 2, 6] 4 (r607 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 2, 6] 3 (r635 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 2, 6] 2 (r649 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 2, 6] 1 (r658 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 2, 6] 0 (r662 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 6] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r664 : Row P [0, 0, 0, 0, 0, 0, 2, 6] 6
    ⟨81010, 4484675, 138918640,
    -18702075, 1390224150, -239032220,
    3481008308, 4971330, -763287240,
    51278340, -260⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 6] 6 (r528 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 5] 6 (r451 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 2, 6] 5 (r663 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 2, 6] 4 (r607 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 2, 6] 3 (r635 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 2, 6] 2 (r649 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 2, 6] 1 (r658 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 2, 6] 0 (r662 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 6] 6) t
  exact u

private theorem r665 : Row P [0, 0, 0, 0, 0, 1, 2, 7] 4
    ⟨15, 3621, 268892,
    -11911, 6641268, -402540,
    48833988, 1755, -3063000,
    71400, 62528340⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 7] 4 (r455 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 2, 7] 3 (r609 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 2, 7] 2 (r637 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 2, 7] 1 (r651 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 2, 7] 0 (r659 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 7] 4) t
  exact u

private theorem r666 : Row P [0, 0, 0, 0, 0, 0, 2, 7] 5
    ⟨400, 46540, 2442430,
    -180225, 46693111, -4173905,
    285550469, 41250, -24989835,
    869610, 319395160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 7] 5 (r530 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 6] 5 (r453 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 2, 7] 4 (r665 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 2, 7] 3 (r609 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 2, 7] 2 (r637 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 2, 7] 1 (r651 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 2, 7] 0 (r659 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 7] 5) t
  exact u

private theorem r667 : Row P [0, 0, 0, 0, 0, 1, 2, 8] 3
    ⟨0, 14, 2605,
    -39, 131640, -3438,
    1976730, 0, -53070,
    480, 6454020⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 8] 3 (r457 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 2, 8] 2 (r611 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 2, 8] 1 (r639 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 2, 8] 0 (r652 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 8] 3) t
  exact u

private theorem r668 : Row P [0, 0, 0, 0, 0, 0, 2, 8] 4
    ⟨1, 303, 29344,
    -1071, 1017059, -47745,
    11887134, 171, -512541,
    9225, 32553444⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 8] 4 (r532 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 7] 4 (r455 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 2, 8] 3 (r667 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 2, 8] 2 (r611 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 2, 8] 1 (r639 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 2, 8] 0 (r652 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 8] 4) t
  exact u

private theorem r669 : Row P [0, 0, 0, 0, 0, 1, 2, 9] 2
    ⟨0, 0, 13,
    0, 1695, -12,
    52230, 0, -480,
    0, 348120⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 9] 2 (r459 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 9] 1 (r613 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 9] 0 (r640 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 9] 2) t
  exact u

private theorem r670 : Row P [0, 0, 0, 0, 0, 0, 2, 9] 3
    ⟨0, 1, 234,
    -3, 15570, -335,
    330585, 0, -6855,
    51, 1732320⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 9] 3 (r534 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 8] 3 (r457 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 9] 2 (r669 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 9] 1 (r613 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 9] 0 (r640 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 9] 3) t
  exact u

private theorem r671 : Row P [0, 0, 0, 0, 0, 1, 2, 10] 1
    ⟨0, 0, 0,
    0, 12, 0,
    960, 0, 0,
    0, 13080⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 10] 1 (r461 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 10] 0 (r614 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 10] 1) t
  exact u

private theorem r672 : Row P [0, 0, 0, 0, 0, 0, 2, 10] 2
    ⟨0, 0, 1,
    0, 165, -1,
    6745, 0, -51,
    0, 64160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 10] 2 (r536 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 9] 2 (r459 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 10] 1 (r671 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 10] 0 (r614 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 10] 2) t
  exact u

private theorem r673 : Row P [0, 0, 0, 0, 0, 1, 2, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    11, 0, 0,
    0, 385⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 2, 11] 0 (r462 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 11] 0) t
  exact u

private theorem r674 : Row P [0, 0, 0, 0, 0, 0, 2, 11] 1
    ⟨0, 0, 0,
    0, 1, 0,
    102, 0, 0,
    0, 1860⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 11] 1 (r538 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 10] 1 (r461 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 11] 0 (r673 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 11] 1) t
  exact u

private theorem r675 : Row P [0, 0, 0, 0, 0, 0, 2, 12] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 45⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 12] 0 (r540 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 11] 0 (r462 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 12] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r676 : Row P [0, 0, 0, 0, 0, 0, 1, 2] 11
    ⟨34184669588190, -323861585487825, 274909656414470,
    575444722475700, -123793159068920, -459787319590390,
    27871197930940, -102758512459680, 63590009712240,
    43064825600115, -2407771169440⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 2] 11 (r464 P)
    (prepend_row 11 [2, 0, 0, 0, 0, 0, 0, 2] 10 (r616 P)
    (prepend_row (-55) [3, 0, 0, 0, 0, 0, 0, 2] 9 (r642 P)
    (prepend_row 165 [4, 0, 0, 0, 0, 0, 0, 2] 8 (r654 P)
    (prepend_row (-330) [5, 0, 0, 0, 0, 0, 0, 2] 7 (r661 P)
    (prepend_row 462 [6, 0, 0, 0, 0, 0, 0, 2] 6 (r664 P)
    (prepend_row (-462) [7, 0, 0, 0, 0, 0, 0, 2] 5 (r666 P)
    (prepend_row 330 [8, 0, 0, 0, 0, 0, 0, 2] 4 (r668 P)
    (prepend_row (-165) [9, 0, 0, 0, 0, 0, 0, 2] 3 (r670 P)
    (prepend_row 55 [10, 0, 0, 0, 0, 0, 0, 2] 2 (r672 P)
    (prepend_row (-11) [11, 0, 0, 0, 0, 0, 0, 2] 1 (r674 P)
    (prepend_row 1 [12, 0, 0, 0, 0, 0, 0, 2] 0 (r675 P)
    (done_row P)))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2] 11) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r677 : Row P [0, 0, 0, 0, 0, 0, 0, 2] 12
    ⟨318670633631691, -3155212182290960, 2773376294704730,
    5917239562791975, -1296610004808150, -4941476299546270,
    304829929745290, -1135076057708670, 719009375993370,
    488469537552150, -27764143315720⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1] 12 (r543 P)
    (prepend_row 12 [1, 0, 0, 0, 0, 0, 0, 2] 11 (r676 P)
    (prepend_row (-66) [2, 0, 0, 0, 0, 0, 0, 2] 10 (r616 P)
    (prepend_row 220 [3, 0, 0, 0, 0, 0, 0, 2] 9 (r642 P)
    (prepend_row (-495) [4, 0, 0, 0, 0, 0, 0, 2] 8 (r654 P)
    (prepend_row 792 [5, 0, 0, 0, 0, 0, 0, 2] 7 (r661 P)
    (prepend_row (-924) [6, 0, 0, 0, 0, 0, 0, 2] 6 (r664 P)
    (prepend_row 792 [7, 0, 0, 0, 0, 0, 0, 2] 5 (r666 P)
    (prepend_row (-495) [8, 0, 0, 0, 0, 0, 0, 2] 4 (r668 P)
    (prepend_row 220 [9, 0, 0, 0, 0, 0, 0, 2] 3 (r670 P)
    (prepend_row (-66) [10, 0, 0, 0, 0, 0, 0, 2] 2 (r672 P)
    (prepend_row 12 [11, 0, 0, 0, 0, 0, 0, 2] 1 (r674 P)
    (prepend_row (-1) [12, 0, 0, 0, 0, 0, 0, 2] 0 (r675 P)
    (done_row P))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2] 12) t
  exact u

private theorem r678 : Row P [0, 0, 0, 1, 3, 3, 3, 3] 1
    ⟨0, 288, 0,
    7488, 0, 0,
    0, 9408, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 3, 3, 3, 3] 1 (r466 P)
    (prepend_row 1 [2, 0, 0, 0, 3, 3, 3, 3] 0 (r617 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 3, 3, 3] 1) t
  exact u

private theorem r679 : Row P [0, 0, 0, 0, 3, 3, 3, 3] 2
    ⟨24, 3288, 0,
    40008, 0, 0,
    0, 31528, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 3, 3] 2 (r420 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 3, 3] 2 (r420 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 2, 3] 2 (r420 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 3, 2] 2 (r420 P)
    (prepend_row 2 [1, 0, 0, 0, 3, 3, 3, 3] 1 (r678 P)
    (prepend_row (-1) [2, 0, 0, 0, 3, 3, 3, 3] 0 (r617 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 3, 3] 2) t
  exact u

private theorem r680 : Row P [0, 0, 0, 1, 3, 3, 3, 4] 0
    ⟨0, 0, 66,
    297, 0, 1452,
    0, 803, 0,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 3, 3, 3, 4] 0 (r467 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 3, 3, 3, 4] 0) t
  exact u

private theorem r681 : Row P [0, 0, 0, 0, 3, 3, 3, 4] 1
    ⟨0, 60, 540,
    1905, 0, 6360,
    0, 2865, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 3, 4] 1 (r422 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 3, 4] 1 (r422 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 2, 4] 1 (r422 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 3, 3] 1 (r466 P)
    (prepend_row 1 [1, 0, 0, 0, 3, 3, 3, 4] 0 (r680 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 3, 4] 1) t
  exact u

private theorem r682 : Row P [0, 0, 0, 0, 3, 3, 3, 5] 0
    ⟨0, 0, 24,
    48, 276, 552,
    0, 145, 900,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 3, 5] 0 (r423 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 3, 5] 0 (r423 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 2, 5] 0 (r423 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 3, 4] 0 (r467 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 3, 5] 0) t
  exact u

private theorem r683 : Row P [0, 0, 0, 0, 1, 3, 3, 3] 4
    ⟨20304, 1000068, 27792,
    4679052, -3312, 324096,
    0, 565728, -10800,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 3, 3] 4 (r469 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 3, 3, 3] 3 (r619 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 3, 3, 3] 2 (r679 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 3, 3, 3] 1 (r681 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 3, 3, 3] 0 (r682 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 3] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r684 : Row P [0, 0, 0, 0, 0, 3, 3, 3] 5
    ⟨257760, 7623300, 527160,
    20656410, -101460, 3991440,
    4920, -2404288, -234480,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 3] 5 (r425 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 3] 5 (r425 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 2] 5 (r425 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 3, 3, 3] 4 (r683 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 3, 3, 3] 3 (r619 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 3, 3, 3] 2 (r679 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 3, 3, 3] 1 (r681 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 3, 3, 3] 0 (r682 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 3] 5) t
  exact u

private theorem r685 : Row P [0, 0, 0, 0, 3, 3, 4, 4] 0
    ⟨0, 0, 24,
    78, 0, 668,
    0, 242, 0,
    300, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 4, 4] 0 (r426 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 4, 4] 0 (r426 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 3, 4] 0 (r467 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 4, 3] 0 (r467 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 4, 4] 0) t
  exact u

private theorem r686 : Row P [0, 0, 0, 0, 1, 3, 3, 4] 3
    ⟨168, 24736, 176348,
    280197, 0, 1050216,
    0, 164085, 0,
    3600, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 3, 4] 3 (r471 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 3, 3, 4] 2 (r621 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 3, 3, 4] 1 (r681 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 3, 3, 4] 0 (r685 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 4] 3) t
  exact u

private theorem r687 : Row P [0, 0, 0, 0, 0, 3, 3, 4] 4
    ⟨3390, 234230, 1243560,
    1533890, -630, 4911068,
    0, 392709, -2660,
    62200, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 4] 4 (r428 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 4] 4 (r428 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3] 4 (r469 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 3, 3, 4] 3 (r686 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 3, 3, 4] 2 (r621 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 3, 3, 4] 1 (r681 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 3, 3, 4] 0 (r685 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 4] 4) t
  exact u

private theorem r688 : Row P [0, 0, 0, 0, 1, 3, 3, 5] 2
    ⟨0, 260, 8344,
    7796, 71516, 87912,
    0, 10662, 149880,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 3, 5] 2 (r473 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 3, 3, 5] 1 (r623 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 3, 3, 5] 0 (r682 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 5] 2) t
  exact u

private theorem r689 : Row P [0, 0, 0, 0, 0, 3, 3, 5] 3
    ⟨20, 3832, 68620,
    51485, 425670, 429772,
    0, 34890, 617540,
    1640, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 5] 3 (r430 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 5] 3 (r430 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 4] 3 (r471 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 3, 3, 5] 2 (r688 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 3, 3, 5] 1 (r623 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 3, 3, 5] 0 (r682 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 5] 3) t
  exact u

private theorem r690 : Row P [0, 0, 0, 0, 1, 3, 3, 6] 1
    ⟨0, 0, 144,
    108, 4656, 3552,
    19680, 408, 16080,
    0, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 3, 6] 1 (r475 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 3, 3, 6] 0 (r624 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 6] 1) t
  exact u

private theorem r691 : Row P [0, 0, 0, 0, 0, 3, 3, 6] 2
    ⟨0, 30, 1680,
    1013, 30260, 18660,
    99060, 1523, 67140,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 6] 2 (r432 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 6] 2 (r432 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 5] 2 (r473 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 3, 3, 6] 1 (r690 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 3, 3, 6] 0 (r624 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 6] 2) t
  exact u

private theorem r692 : Row P [0, 0, 0, 0, 1, 3, 3, 7] 0
    ⟨0, 0, 0,
    0, 132, 88,
    1760, 11, 880,
    0, 2420⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 3, 7] 0 (r476 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 7] 0) t
  exact u

private theorem r693 : Row P [0, 0, 0, 0, 0, 3, 3, 7] 1
    ⟨0, 0, 20,
    11, 1020, 520,
    9080, 45, 3720,
    0, 10600⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 7] 1 (r434 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 7] 1 (r434 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 6] 1 (r475 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 3, 3, 7] 0 (r692 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 7] 1) t
  exact u

private theorem r694 : Row P [0, 0, 0, 0, 0, 3, 3, 8] 0
    ⟨0, 0, 0,
    0, 20, 10,
    420, 1, 140,
    0, 1220⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 8] 0 (r435 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 8] 0 (r435 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 7] 0 (r476 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r695 : Row P [0, 0, 0, 0, 0, 1, 3, 3] 7
    ⟨153748140, 1592447920, 668679760,
    -2736970894, -216759450, 2563358820,
    28405720, -1976327649, -309544060,
    14894600, -949960⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 3, 3] 7 (r478 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 3, 3] 6 (r626 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 3, 3] 5 (r684 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 3, 3] 4 (r687 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 3, 3] 3 (r689 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 3, 3] 2 (r691 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 3, 3] 1 (r693 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 3, 3] 0 (r694 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r696 : Row P [0, 0, 0, 0, 0, 0, 3, 3] 8
    ⟨1551694480, 9329488784, 7856327040,
    -28757988400, -2799701370, 20587036844,
    428666720, -8665147715, -2864003220,
    294165760, -19141160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3] 8 (r437 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2] 8 (r437 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 3, 3] 7 (r695 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 3, 3] 6 (r626 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 3, 3] 5 (r684 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 3, 3] 4 (r687 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 3, 3] 3 (r689 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 3, 3] 2 (r691 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 3, 3] 1 (r693 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 3, 3] 0 (r694 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3] 8) t
  exact u

private theorem r697 : Row P [0, 0, 0, 0, 1, 3, 4, 4] 2
    ⟨0, 390, 7850,
    13130, 0, 125520,
    0, 21900, 0,
    76740, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 4, 4] 2 (r480 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 3, 4, 4] 1 (r628 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 3, 4, 4] 0 (r685 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 4, 4] 2) t
  exact u

private theorem r698 : Row P [0, 0, 0, 0, 0, 3, 4, 4] 3
    ⟨30, 5580, 61740,
    86430, 0, 619830,
    0, 76980, 0,
    332910, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 4, 4] 3 (r439 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 4] 3 (r471 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4, 3] 3 (r471 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 3, 4, 4] 2 (r697 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 3, 4, 4] 1 (r628 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 3, 4, 4] 0 (r685 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 4, 4] 3) t
  exact u

private theorem r699 : Row P [0, 0, 0, 0, 1, 3, 4, 5] 1
    ⟨0, 0, 192,
    264, 2124, 7392,
    0, 1224, 10560,
    8040, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 4, 5] 1 (r482 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 3, 4, 5] 0 (r629 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 4, 5] 1) t
  exact u

private theorem r700 : Row P [0, 0, 0, 0, 0, 3, 4, 5] 2
    ⟨0, 60, 2091,
    2426, 13055, 38462,
    0, 4719, 44590,
    34390, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 4, 5] 2 (r441 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 5] 2 (r473 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4, 4] 2 (r480 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 3, 4, 5] 1 (r699 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 3, 4, 5] 0 (r629 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 4, 5] 2) t
  exact u

private theorem r701 : Row P [0, 0, 0, 0, 1, 3, 4, 6] 0
    ⟨0, 0, 0,
    0, 132, 253,
    715, 44, 1155,
    440, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 4, 6] 0 (r483 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 4, 6] 0) t
  exact u

private theorem r702 : Row P [0, 0, 0, 0, 0, 3, 4, 6] 1
    ⟨0, 0, 35,
    35, 930, 1437,
    3525, 180, 4875,
    1860, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 4, 6] 1 (r443 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 6] 1 (r475 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4, 5] 1 (r482 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 3, 4, 6] 0 (r701 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 4, 6] 1) t
  exact u

private theorem r703 : Row P [0, 0, 0, 0, 0, 3, 4, 7] 0
    ⟨0, 0, 0,
    0, 30, 36,
    340, 5, 275,
    70, 375⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 4, 7] 0 (r444 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 7] 0 (r476 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4, 6] 0 (r483 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 4, 7] 0) t
  exact u

private theorem r704 : Row P [0, 0, 0, 0, 0, 1, 3, 4] 6
    ⟨2246050, 69934650, 465786720,
    29902320, -2678820, 369352554,
    270870, -180740475, -9026850,
    93468240, -4500⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 3, 4] 6 (r485 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 3, 4] 5 (r631 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 3, 4] 4 (r687 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 3, 4] 3 (r698 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 3, 4] 2 (r700 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 3, 4] 1 (r702 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 3, 4] 0 (r703 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 4] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r705 : Row P [0, 0, 0, 0, 0, 0, 3, 4] 7
    ⟨25848690, 533831200, 3355293242,
    -396550833, -40821945, 1073758409,
    5258380, -1060323657, -101188380,
    811698480, -155740⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 4] 7 (r446 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3] 7 (r478 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 3, 4] 6 (r704 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 3, 4] 5 (r631 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 3, 4] 4 (r687 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 3, 4] 3 (r698 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 3, 4] 2 (r700 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 3, 4] 1 (r702 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 3, 4] 0 (r703 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 4] 7) t
  exact u

private theorem r706 : Row P [0, 0, 0, 0, 1, 3, 5, 5] 0
    ⟨0, 0, 0,
    0, 88, 352,
    0, 66, 1012,
    880, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 3, 5, 5] 0 (r486 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 5, 5] 0) t
  exact u

private theorem r707 : Row P [0, 0, 0, 0, 0, 3, 5, 5] 1
    ⟨0, 0, 40,
    50, 592, 1992,
    0, 270, 4272,
    3720, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 5, 5] 1 (r448 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4, 5] 1 (r482 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 5, 4] 1 (r482 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 3, 5, 5] 0 (r706 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 5, 5] 1) t
  exact u

private theorem r708 : Row P [0, 0, 0, 0, 0, 3, 5, 6] 0
    ⟨0, 0, 0,
    0, 25, 65,
    101, 10, 317,
    210, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 5, 6] 0 (r449 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4, 6] 0 (r483 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 5, 5] 0 (r486 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 5, 6] 0) t
  exact u

private theorem r709 : Row P [0, 0, 0, 0, 0, 1, 3, 5] 5
    ⟨18776, 1404720, 24781140,
    3778520, 131878220, 37460900,
    1212, -6287790, 57100924,
    4591720, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 3, 5] 5 (r488 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 3, 5] 4 (r633 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 3, 5] 3 (r689 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 3, 5] 2 (r700 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 3, 5] 1 (r707 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 3, 5] 0 (r708 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 5] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r710 : Row P [0, 0, 0, 0, 0, 0, 3, 5] 6
    ⟨273836, 12762550, 188298740,
    10306800, 836355324, 133370538,
    39562, -41324745, 173273654,
    44929100, -580⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 5] 6 (r451 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4] 6 (r485 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 3, 5] 5 (r709 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 3, 5] 4 (r633 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 3, 5] 3 (r689 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 3, 5] 2 (r700 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 3, 5] 1 (r707 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 3, 5] 0 (r708 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 5] 6) t
  exact u

private theorem r711 : Row P [0, 0, 0, 0, 0, 1, 3, 6] 4
    ⟨75, 15615, 620300,
    108653, 8819220, 1843704,
    27209448, -129807, 7202736,
    94200, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 3, 6] 4 (r490 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 3, 6] 3 (r635 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 3, 6] 2 (r691 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 3, 6] 1 (r702 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 3, 6] 0 (r708 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 6] 4) t
  exact u

private theorem r712 : Row P [0, 0, 0, 0, 0, 0, 3, 6] 5
    ⟨1806, 180320, 5223790,
    553995, 58443285, 8064605,
    152997999, -967790, 26742799,
    1137010, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 6] 5 (r453 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 5] 5 (r488 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 3, 6] 4 (r711 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 3, 6] 3 (r635 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 3, 6] 2 (r691 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 3, 6] 1 (r702 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 3, 6] 0 (r708 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 6] 5) t
  exact u

private theorem r713 : Row P [0, 0, 0, 0, 0, 1, 3, 7] 3
    ⟨0, 84, 8880,
    1671, 283140, 54492,
    2304780, -1695, 429000,
    840, 2816700⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 3, 7] 3 (r492 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 3, 7] 2 (r637 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 3, 7] 1 (r693 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 3, 7] 0 (r703 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 7] 3) t
  exact u

private theorem r714 : Row P [0, 0, 0, 0, 0, 0, 3, 7] 4
    ⟨6, 1568, 89944,
    11904, 2015094, 278960,
    13134828, -15369, 1747348,
    16000, 14074620⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 7] 4 (r455 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 6] 4 (r490 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 3, 7] 3 (r713 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 3, 7] 2 (r637 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 3, 7] 1 (r693 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 3, 7] 0 (r703 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 7] 4) t
  exact u

private theorem r715 : Row P [0, 0, 0, 0, 0, 1, 3, 8] 2
    ⟨0, 0, 65,
    13, 5480, 1050,
    98310, -12, 16650,
    0, 302040⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 3, 8] 2 (r494 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 3, 8] 1 (r639 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 3, 8] 0 (r694 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 8] 2) t
  exact u

private theorem r716 : Row P [0, 0, 0, 0, 0, 0, 3, 8] 3
    ⟨0, 7, 995,
    150, 44460, 6412,
    573765, -165, 71675,
    110, 1489140⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 8] 3 (r457 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 7] 3 (r492 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 3, 8] 2 (r715 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 3, 8] 1 (r639 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 3, 8] 0 (r694 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 8] 3) t
  exact u

private theorem r717 : Row P [0, 0, 0, 0, 0, 1, 3, 9] 1
    ⟨0, 0, 0,
    0, 60, 12,
    2760, 0, 480,
    0, 16920⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 3, 9] 1 (r496 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 3, 9] 0 (r640 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 9] 1) t
  exact u

private theorem r718 : Row P [0, 0, 0, 0, 0, 0, 3, 9] 2
    ⟨0, 0, 6,
    1, 665, 102,
    16820, -1, 2150,
    0, 82240⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 9] 2 (r459 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 8] 2 (r494 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 3, 9] 1 (r717 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 3, 9] 0 (r640 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 9] 2) t
  exact u

private theorem r719 : Row P [0, 0, 0, 0, 0, 1, 3, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    55, 0, 11,
    0, 660⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 3, 10] 0 (r497 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 10] 0) t
  exact u

private theorem r720 : Row P [0, 0, 0, 0, 0, 0, 3, 10] 1
    ⟨0, 0, 0,
    0, 6, 1,
    365, 0, 51,
    0, 3160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 10] 1 (r461 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 9] 1 (r496 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 3, 10] 0 (r719 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 10] 1) t
  exact u

private theorem r721 : Row P [0, 0, 0, 0, 0, 0, 3, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    6, 0, 1,
    0, 95⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 11] 0 (r462 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 10] 0 (r497 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 11] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r722 : Row P [0, 0, 0, 0, 0, 0, 1, 3] 10
    ⟨937495876464, -3402438812220, 7011568654860,
    -9335415114270, -3035627308560, 868501105150,
    630384770750, 6625874335995, -659298746610,
    769431617880, -45486012740⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 3] 10 (r499 P)
    (prepend_row 10 [2, 0, 0, 0, 0, 0, 0, 3] 9 (r642 P)
    (prepend_row (-45) [3, 0, 0, 0, 0, 0, 0, 3] 8 (r696 P)
    (prepend_row 120 [4, 0, 0, 0, 0, 0, 0, 3] 7 (r705 P)
    (prepend_row (-210) [5, 0, 0, 0, 0, 0, 0, 3] 6 (r710 P)
    (prepend_row 252 [6, 0, 0, 0, 0, 0, 0, 3] 5 (r712 P)
    (prepend_row (-210) [7, 0, 0, 0, 0, 0, 0, 3] 4 (r714 P)
    (prepend_row 120 [8, 0, 0, 0, 0, 0, 0, 3] 3 (r716 P)
    (prepend_row (-45) [9, 0, 0, 0, 0, 0, 0, 3] 2 (r718 P)
    (prepend_row 10 [10, 0, 0, 0, 0, 0, 0, 3] 1 (r720 P)
    (prepend_row (-1) [11, 0, 0, 0, 0, 0, 0, 3] 0 (r721 P)
    (done_row P))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3] 10) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r723 : Row P [0, 0, 0, 0, 0, 0, 0, 3] 11
    ⟨8984346276444, -44318079011250, 72955769491990,
    -45509983605515, -32933320312200, -19286479642760,
    7214282778710, 51232326765950, -1966713264570,
    9407627796105, -564864181280⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2] 11 (r464 P)
    (prepend_row 11 [1, 0, 0, 0, 0, 0, 0, 3] 10 (r722 P)
    (prepend_row (-55) [2, 0, 0, 0, 0, 0, 0, 3] 9 (r642 P)
    (prepend_row 165 [3, 0, 0, 0, 0, 0, 0, 3] 8 (r696 P)
    (prepend_row (-330) [4, 0, 0, 0, 0, 0, 0, 3] 7 (r705 P)
    (prepend_row 462 [5, 0, 0, 0, 0, 0, 0, 3] 6 (r710 P)
    (prepend_row (-462) [6, 0, 0, 0, 0, 0, 0, 3] 5 (r712 P)
    (prepend_row 330 [7, 0, 0, 0, 0, 0, 0, 3] 4 (r714 P)
    (prepend_row (-165) [8, 0, 0, 0, 0, 0, 0, 3] 3 (r716 P)
    (prepend_row 55 [9, 0, 0, 0, 0, 0, 0, 3] 2 (r718 P)
    (prepend_row (-11) [10, 0, 0, 0, 0, 0, 0, 3] 1 (r720 P)
    (prepend_row 1 [11, 0, 0, 0, 0, 0, 0, 3] 0 (r721 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3] 11) t
  exact u

private theorem r724 : Row P [0, 0, 0, 0, 1, 4, 4, 4] 1
    ⟨0, 0, 216,
    432, 0, 9432,
    0, 2448, 0,
    7560, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 4, 4, 4] 1 (r501 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 4, 4, 4] 0 (r643 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 4, 4, 4] 1) t
  exact u

private theorem r725 : Row P [0, 0, 0, 0, 0, 4, 4, 4] 2
    ⟨0, 90, 2220,
    3840, 0, 46890,
    0, 9690, 0,
    32130, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 4, 4] 2 (r480 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 3, 4] 2 (r480 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 4, 3] 2 (r480 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 4, 4, 4] 1 (r724 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 4, 4, 4] 0 (r643 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 4, 4] 2) t
  exact u

private theorem r726 : Row P [0, 0, 0, 0, 1, 4, 4, 5] 0
    ⟨0, 0, 0,
    0, 66, 484,
    0, 132, 550,
    616, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 4, 4, 5] 0 (r502 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 4, 4, 5] 0) t
  exact u

private theorem r727 : Row P [0, 0, 0, 0, 0, 4, 4, 5] 1
    ⟨0, 0, 50,
    80, 420, 2502,
    0, 540, 2310,
    2586, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 4, 5] 1 (r482 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 3, 5] 1 (r482 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 4, 4] 1 (r501 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 4, 4, 5] 0 (r726 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 4, 5] 1) t
  exact u

private theorem r728 : Row P [0, 0, 0, 0, 0, 4, 4, 6] 0
    ⟨0, 0, 0,
    0, 30, 90,
    130, 20, 260,
    136, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 4, 6] 0 (r483 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 3, 6] 0 (r483 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 4, 5] 0 (r502 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 4, 6] 0) t
  exact u

private theorem r729 : Row P [0, 0, 0, 0, 0, 1, 4, 4] 5
    ⟨27660, 2000400, 21814550,
    10346300, -26940, 113228550,
    1560, -13064460, -147030,
    105638442, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 4, 4] 5 (r504 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 4, 4] 4 (r645 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 4, 4] 3 (r698 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 4, 4] 2 (r725 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 4, 4] 1 (r727 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 4, 4] 0 (r728 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 4] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r730 : Row P [0, 0, 0, 0, 0, 0, 4, 4] 6
    ⟨397510, 17801400, 161551740,
    51149070, -533400, 594279714,
    50850, -89591460, -2113680,
    538580952, -750⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 4] 6 (r485 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 3] 6 (r485 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 4, 4] 5 (r729 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 4, 4] 4 (r645 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 4, 4] 3 (r698 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 4, 4] 2 (r725 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 4, 4] 1 (r727 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 4, 4] 0 (r728 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 4] 6) t
  exact u

private theorem r731 : Row P [0, 0, 0, 0, 0, 4, 5, 5] 0
    ⟨0, 0, 0,
    0, 20, 120,
    0, 30, 192,
    192, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 3, 5, 5] 0 (r486 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 4, 5] 0 (r502 P)
    (prepend_row 1 [0, 0, 0, 0, 4, 5, 4] 0 (r502 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 4, 5, 5] 0) t
  exact u

private theorem r732 : Row P [0, 0, 0, 0, 0, 1, 4, 5] 4
    ⟨150, 30075, 742736,
    378626, 3735030, 6993516,
    0, -395271, 9066756,
    9983808, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 4, 5] 4 (r506 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 4, 5] 3 (r647 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 4, 5] 2 (r700 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 4, 5] 1 (r727 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 4, 5] 0 (r731 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 5] 4) t
  exact u

private theorem r733 : Row P [0, 0, 0, 0, 0, 0, 4, 5] 5
    ⟨3521, 336490, 6022110,
    2407785, 23974415, 38602815,
    231, -3040110, 41843289,
    49520058, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 5] 5 (r488 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4] 5 (r504 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 4, 5] 4 (r732 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 4, 5] 3 (r647 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 4, 5] 2 (r700 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 4, 5] 1 (r727 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 4, 5] 0 (r731 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 5] 5) t
  exact u

private theorem r734 : Row P [0, 0, 0, 0, 0, 1, 4, 6] 3
    ⟨0, 210, 14637,
    7035, 249480, 242397,
    906105, -6780, 954555,
    499872, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 4, 6] 3 (r508 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 4, 6] 2 (r649 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 4, 6] 1 (r702 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 4, 6] 0 (r728 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 6] 3) t
  exact u

private theorem r735 : Row P [0, 0, 0, 0, 0, 0, 4, 6] 4
    ⟨15, 3760, 141446,
    56061, 1705215, 1424791,
    4989159, -62466, 4421141,
    2433734, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 6] 4 (r490 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 5] 4 (r506 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 4, 6] 3 (r734 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 4, 6] 2 (r649 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 4, 6] 1 (r702 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 4, 6] 0 (r728 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 6] 4) t
  exact u

private theorem r736 : Row P [0, 0, 0, 0, 0, 1, 4, 7] 2
    ⟨0, 0, 143,
    65, 7635, 5418,
    80940, -60, 51690,
    17490, 93000⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 4, 7] 2 (r510 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 4, 7] 1 (r651 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 4, 7] 0 (r703 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 7] 2) t
  exact u

private theorem r737 : Row P [0, 0, 0, 0, 0, 0, 4, 7] 3
    ⟨0, 21, 2064,
    792, 58725, 35745,
    450255, -825, 239715,
    83706, 455850⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 7] 3 (r492 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 6] 3 (r508 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 4, 7] 2 (r736 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 4, 7] 1 (r651 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 4, 7] 0 (r703 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 7] 3) t
  exact u

private theorem r738 : Row P [0, 0, 0, 0, 0, 1, 4, 8] 1
    ⟨0, 0, 0,
    0, 120, 72,
    3660, 0, 1920,
    480, 10380⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 4, 8] 1 (r512 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 4, 8] 0 (r652 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 8] 1) t
  exact u

private theorem r739 : Row P [0, 0, 0, 0, 0, 0, 4, 8] 2
    ⟨0, 0, 16,
    6, 1235, 632,
    20745, -6, 8905,
    2260, 50160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 8] 2 (r494 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 7] 2 (r510 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 4, 8] 1 (r738 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 4, 8] 0 (r652 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 8] 2) t
  exact u

private theorem r740 : Row P [0, 0, 0, 0, 0, 1, 4, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    110, 0, 55,
    11, 605⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 4, 9] 0 (r513 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 9] 0) t
  exact u

private theorem r741 : Row P [0, 0, 0, 0, 0, 0, 4, 9] 1
    ⟨0, 0, 0,
    0, 15, 7,
    645, 0, 255,
    51, 2880⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 9] 1 (r496 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 8] 1 (r512 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 4, 9] 0 (r740 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 9] 1) t
  exact u

private theorem r742 : Row P [0, 0, 0, 0, 0, 0, 4, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    15, 0, 6,
    1, 115⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 10] 0 (r497 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 9] 0 (r513 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r743 : Row P [0, 0, 0, 0, 0, 0, 1, 4] 9
    ⟨15575999418, 99730716120, 1498334113332,
    -908863548138, -49379179725, -2650827723093,
    9682049637, 408868404468, -84369167685,
    708487361337, -554906580⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 4] 9 (r515 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 0, 4] 8 (r654 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 0, 4] 7 (r705 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 0, 4] 6 (r730 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 0, 4] 5 (r733 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 0, 4] 4 (r735 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 0, 4] 3 (r737 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 0, 4] 2 (r739 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 0, 4] 1 (r741 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 0, 4] 0 (r742 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r744 : Row P [0, 0, 0, 0, 0, 0, 0, 4] 10
    ⟨158471102664, 523240186560, 11528869401390,
    -7337316205485, -568950541215, -20361598444195,
    118469178695, 3604475939085, -721277082715,
    5701715584850, -7684201910⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3] 10 (r499 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 0, 4] 9 (r743 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 0, 4] 8 (r654 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 0, 4] 7 (r705 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 0, 4] 6 (r730 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 0, 4] 5 (r733 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 0, 4] 4 (r735 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 0, 4] 3 (r737 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 0, 4] 2 (r739 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 0, 4] 1 (r741 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 0, 4] 0 (r742 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4] 10) t
  exact u

private theorem r745 : Row P [0, 0, 0, 0, 0, 1, 5, 5] 3
    ⟨0, 280, 16388,
    10650, 155820, 369792,
    0, -10170, 977256,
    998784, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 5, 5] 3 (r517 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 5, 5] 2 (r656 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 5, 5] 1 (r707 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 5, 5] 0 (r731 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 5, 5] 3) t
  exact u

private theorem r746 : Row P [0, 0, 0, 0, 0, 0, 5, 5] 4
    ⟨20, 4962, 155672,
    86328, 1040608, 2212128,
    0, -93924, 4637928,
    4849248, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 4, 5] 4 (r506 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 5, 4] 4 (r506 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 5, 5] 3 (r745 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 5, 5] 2 (r656 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 5, 5] 1 (r707 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 5, 5] 0 (r731 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 5, 5] 4) t
  exact u

private theorem r747 : Row P [0, 0, 0, 0, 0, 1, 5, 6] 2
    ⟨0, 0, 195,
    130, 6109, 10920,
    24294, -120, 69516,
    52470, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 5, 6] 2 (r519 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 5, 6] 1 (r658 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 5, 6] 0 (r708 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 5, 6] 2) t
  exact u

private theorem r748 : Row P [0, 0, 0, 0, 0, 0, 5, 6] 3
    ⟨0, 35, 2740,
    1605, 45504, 73148,
    131082, -1650, 328036,
    250828, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 4, 6] 3 (r508 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 5, 5] 3 (r517 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 5, 6] 2 (r747 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 5, 6] 1 (r658 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 5, 6] 0 (r708 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 5, 6] 3) t
  exact u

private theorem r749 : Row P [0, 0, 0, 0, 0, 1, 5, 7] 1
    ⟨0, 0, 0,
    0, 132, 180,
    2292, 0, 3360,
    1920, 2460⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 5, 7] 1 (r521 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 5, 7] 0 (r659 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 5, 7] 1) t
  exact u

private theorem r750 : Row P [0, 0, 0, 0, 0, 0, 5, 7] 2
    ⟨0, 0, 26,
    15, 1306, 1594,
    12454, -15, 15718,
    9040, 11840⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 4, 7] 2 (r510 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 5, 6] 2 (r519 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 5, 7] 1 (r749 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 5, 7] 0 (r659 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 5, 7] 2) t
  exact u

private theorem r751 : Row P [0, 0, 0, 0, 0, 1, 5, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    110, 0, 121,
    55, 286⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 5, 8] 0 (r522 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 5, 8] 0) t
  exact u

private theorem r752 : Row P [0, 0, 0, 0, 0, 0, 5, 8] 1
    ⟨0, 0, 0,
    0, 21, 21,
    606, 0, 561,
    255, 1356⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 4, 8] 1 (r512 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 5, 7] 1 (r521 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 5, 8] 0 (r751 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 5, 8] 1) t
  exact u

private theorem r753 : Row P [0, 0, 0, 0, 0, 0, 5, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    20, 0, 16,
    6, 81⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 4, 9] 0 (r513 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 5, 8] 0 (r522 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 5, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r754 : Row P [0, 0, 0, 0, 0, 0, 1, 5] 8
    ⟨172514328, 3893496320, 77709199568,
    -24173297400, 308806006124, -163627049320,
    106371560, 10400804610, -224840036320,
    42354958592, -4517468⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 5] 8 (r524 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 0, 5] 7 (r661 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 0, 5] 6 (r710 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 0, 5] 5 (r733 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 0, 5] 4 (r746 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 0, 5] 3 (r748 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 0, 5] 2 (r750 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 0, 5] 1 (r752 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 0, 5] 0 (r753 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 5] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r755 : Row P [0, 0, 0, 0, 0, 0, 0, 5] 9
    ⟨1931284530, 30503156208, 603027214608,
    -216342623448, 2104483640040, -1293566726004,
    1435847420, 99103738944, -1607896250462,
    350693550109, -73722236⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4] 9 (r515 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 0, 5] 8 (r754 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 0, 5] 7 (r661 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 0, 5] 6 (r710 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 0, 5] 5 (r733 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 0, 5] 4 (r746 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 0, 5] 3 (r748 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 0, 5] 2 (r750 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 0, 5] 1 (r752 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 0, 5] 0 (r753 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5] 9) t
  exact u

private theorem r756 : Row P [0, 0, 0, 0, 0, 1, 6, 6] 1
    ⟨0, 0, 0,
    0, 120, 240,
    1104, 0, 3840,
    2880, 0⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 6, 6] 1 (r526 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 6, 6] 0 (r662 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 6, 6] 1) t
  exact u

private theorem r757 : Row P [0, 0, 0, 0, 0, 0, 6, 6] 2
    ⟨0, 0, 30,
    20, 1166, 2130,
    5838, -20, 18006,
    13560, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 5, 6] 2 (r519 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 6, 5] 2 (r519 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 6, 6] 1 (r756 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 6, 6] 0 (r662 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 6, 6] 2) t
  exact u

private theorem r758 : Row P [0, 0, 0, 0, 0, 1, 6, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    66, 0, 165,
    110, 55⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 6, 7] 0 (r527 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 6, 7] 0) t
  exact u

private theorem r759 : Row P [0, 0, 0, 0, 0, 0, 6, 7] 1
    ⟨0, 0, 0,
    0, 21, 35,
    349, 0, 765,
    510, 260⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 5, 7] 1 (r521 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 6, 6] 1 (r526 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 6, 7] 0 (r758 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 6, 7] 1) t
  exact u

private theorem r760 : Row P [0, 0, 0, 0, 0, 0, 6, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    16, 0, 26,
    15, 31⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 5, 8] 0 (r522 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 6, 7] 0 (r527 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 6, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r761 : Row P [0, 0, 0, 0, 0, 0, 1, 6] 7
    ⟨1304058, 65779385, 2073661870,
    -374028270, 20269123728, -4737501510,
    50312790104, 161605500, -15261921230,
    1249361020, -23288⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 6] 7 (r529 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 6] 6 (r664 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 6] 5 (r712 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 6] 4 (r735 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 6] 3 (r748 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 6] 2 (r757 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 6] 1 (r759 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 6] 0 (r760 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 6] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r762 : Row P [0, 0, 0, 0, 0, 0, 0, 6] 8
    ⟨16960958, 598542840, 16828631932,
    -3715589150, 141533460642, -39455732218,
    313266911634, 1695139810, -111407228240,
    10870275535, -497728⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 5] 8 (r524 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 6] 7 (r761 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 6] 6 (r664 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 6] 5 (r712 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 6] 4 (r735 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 6] 3 (r748 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 6] 2 (r757 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 6] 1 (r759 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 6] 0 (r760 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 6] 8) t
  exact u

private theorem r763 : Row P [0, 0, 0, 0, 0, 0, 7, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    12, 0, 30,
    20, 10⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 6, 7] 0 (r527 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 7, 6] 0 (r527 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 7, 7] 0) t
  exact u

private theorem r764 : Row P [0, 0, 0, 0, 0, 0, 1, 7] 6
    ⟨6380, 684150, 35490300,
    -3796020, 660198588, -86033850,
    3991917558, 1671705, -517897050,
    23446020, 4502290560⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 7] 6 (r531 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 7] 5 (r666 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 7] 4 (r714 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 7] 3 (r737 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 7] 2 (r750 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 7] 1 (r759 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 7] 0 (r763 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 7] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r765 : Row P [0, 0, 0, 0, 0, 0, 0, 7] 7
    ⟨106869, 7324310, 309860656,
    -43615110, 4773584928, -773518396,
    25026403766, 20200110, -3911123020,
    219822995, 25285637551⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 6] 7 (r529 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 7] 6 (r764 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 7] 5 (r666 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 7] 4 (r714 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 7] 3 (r737 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 7] 2 (r750 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 7] 1 (r759 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 7] 0 (r763 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 7] 7) t
  exact u

private theorem r766 : Row P [0, 0, 0, 0, 0, 0, 1, 8] 5
    ⟨16, 4470, 416990,
    -24780, 13964935, -1063165,
    160757952, 11190, -11421503,
    301105, 444187632⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 8] 5 (r533 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 8] 4 (r668 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 8] 3 (r716 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 8] 2 (r739 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 8] 1 (r752 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 8] 0 (r760 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 8] 5) t
  exact u

private theorem r767 : Row P [0, 0, 0, 0, 0, 0, 0, 8] 6
    ⟨451, 61325, 4094530,
    -361680, 106596462, -10770949,
    1021664519, 171360, -91020448,
    3176870, 2459326087⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 7] 6 (r531 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 8] 5 (r766 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 8] 4 (r668 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 8] 3 (r716 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 8] 2 (r739 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 8] 1 (r752 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 8] 0 (r760 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 8] 6) t
  exact u

private theorem r768 : Row P [0, 0, 0, 0, 0, 0, 1, 9] 4
    ⟨0, 15, 3276,
    -84, 208170, -8744,
    4326420, 39, -177432,
    2580, 22883028⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 9] 4 (r535 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 9] 3 (r670 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 9] 2 (r718 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 9] 1 (r741 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 9] 0 (r753 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 9] 4) t
  exact u

private theorem r769 : Row P [0, 0, 0, 0, 0, 0, 0, 9] 5
    ⟨1, 340, 39560,
    -2015, 1738270, -109070,
    28205381, 980, -1546398,
    33481, 124792472⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 8] 5 (r533 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 9] 4 (r768 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 9] 3 (r670 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 9] 2 (r718 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 9] 1 (r741 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 9] 0 (r753 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 9] 5) t
  exact u

private theorem r770 : Row P [0, 0, 0, 0, 0, 0, 1, 10] 3
    ⟨0, 0, 14,
    0, 2160, -39,
    85485, 0, -1917,
    12, 820620⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 10] 3 (r537 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 10] 2 (r672 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 10] 1 (r720 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 10] 0 (r742 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 10] 3) t
  exact u

private theorem r771 : Row P [0, 0, 0, 0, 0, 0, 0, 10] 4
    ⟨0, 1, 266,
    -6, 21294, -766,
    584955, 3, -19720,
    245, 4404204⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 9] 4 (r535 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 10] 3 (r770 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 10] 2 (r672 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 10] 1 (r720 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 10] 0 (r742 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 10] 4) t
  exact u

private theorem r772 : Row P [0, 0, 0, 0, 0, 0, 1, 11] 2
    ⟨0, 0, 0,
    0, 13, 0,
    1254, 0, -12,
    0, 23040⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 11] 2 (r539 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 11] 1 (r674 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 11] 0 (r721 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 11] 2) t
  exact u

private theorem r773 : Row P [0, 0, 0, 0, 0, 0, 0, 11] 3
    ⟨0, 0, 1,
    0, 189, -3,
    9492, 0, -182,
    1, 121590⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 10] 3 (r537 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 11] 2 (r772 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 11] 1 (r674 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 11] 0 (r721 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 11] 3) t
  exact u

private theorem r774 : Row P [0, 0, 0, 0, 0, 0, 1, 12] 1
    ⟨0, 0, 0,
    0, 0, 0,
    12, 0, 0,
    0, 540⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 12] 1 (r541 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 12] 0 (r675 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 12] 1) t
  exact u

private theorem r775 : Row P [0, 0, 0, 0, 0, 0, 0, 12] 2
    ⟨0, 0, 0,
    0, 1, 0,
    119, 0, -1,
    0, 2800⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 11] 2 (r539 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 12] 1 (r774 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 12] 0 (r675 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 12] 2) t
  exact u

private theorem r776 : Row P [0, 0, 0, 0, 0, 0, 1, 13] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 11⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 13] 0 (r542 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 13] 0) t
  exact u

private theorem r777 : Row P [0, 0, 0, 0, 0, 0, 0, 13] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 56⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 12] 1 (r541 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 13] 0 (r776 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 13] 1) t
  exact u

private theorem r778 : Row P [0, 0, 0, 0, 0, 0, 0, 14] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 13] 0 (r542 P)
    (done_row P))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 14] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r779 : Row P [0, 0, 0, 0, 0, 0, 0, 1] 13
    ⟨5915813740088967, -65980450370892200, 61127152368343490,
    144799153384286115, -30471703579988580, -131353553016085400,
    7776104794797820, -34652371516662900, 21269782895760100,
    14489302745001370, -790949436615040⟩ := by
  have t := (prepend_row 11 [0, 0, 0, 0, 0, 0, 0] 13 (r544 P)
    (prepend_row 13 [2, 0, 0, 0, 0, 0, 0, 0] 12 (r677 P)
    (prepend_row (-78) [3, 0, 0, 0, 0, 0, 0, 0] 11 (r723 P)
    (prepend_row 286 [4, 0, 0, 0, 0, 0, 0, 0] 10 (r744 P)
    (prepend_row (-715) [5, 0, 0, 0, 0, 0, 0, 0] 9 (r755 P)
    (prepend_row 1287 [6, 0, 0, 0, 0, 0, 0, 0] 8 (r762 P)
    (prepend_row (-1716) [7, 0, 0, 0, 0, 0, 0, 0] 7 (r765 P)
    (prepend_row 1716 [8, 0, 0, 0, 0, 0, 0, 0] 6 (r767 P)
    (prepend_row (-1287) [9, 0, 0, 0, 0, 0, 0, 0] 5 (r769 P)
    (prepend_row 715 [10, 0, 0, 0, 0, 0, 0, 0] 4 (r771 P)
    (prepend_row (-286) [11, 0, 0, 0, 0, 0, 0, 0] 3 (r773 P)
    (prepend_row 78 [12, 0, 0, 0, 0, 0, 0, 0] 2 (r775 P)
    (prepend_row (-13) [13, 0, 0, 0, 0, 0, 0, 0] 1 (r777 P)
    (prepend_row 1 [14, 0, 0, 0, 0, 0, 0, 0] 0 (r778 P)
    (done_row P)))))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0] 13) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r780 : Row P [0, 0, 0, 0, 0, 0, 0, 0] 14
    ⟨56937853034914852, -653198245942722480, 619576167489755840,
    1479076258032332960, -316226331226063440, -1378387575122987520,
    82778367279074208, -366607409459351060, 229455616953704232,
    156786659739169824, -8665179422232084⟩ := by
  have t := (prepend_row 14 [1, 0, 0, 0, 0, 0, 0, 0] 13 (r779 P)
    (prepend_row (-91) [2, 0, 0, 0, 0, 0, 0, 0] 12 (r677 P)
    (prepend_row 364 [3, 0, 0, 0, 0, 0, 0, 0] 11 (r723 P)
    (prepend_row (-1001) [4, 0, 0, 0, 0, 0, 0, 0] 10 (r744 P)
    (prepend_row 2002 [5, 0, 0, 0, 0, 0, 0, 0] 9 (r755 P)
    (prepend_row (-3003) [6, 0, 0, 0, 0, 0, 0, 0] 8 (r762 P)
    (prepend_row 3432 [7, 0, 0, 0, 0, 0, 0, 0] 7 (r765 P)
    (prepend_row (-3003) [8, 0, 0, 0, 0, 0, 0, 0] 6 (r767 P)
    (prepend_row 2002 [9, 0, 0, 0, 0, 0, 0, 0] 5 (r769 P)
    (prepend_row (-1001) [10, 0, 0, 0, 0, 0, 0, 0] 4 (r771 P)
    (prepend_row 364 [11, 0, 0, 0, 0, 0, 0, 0] 3 (r773 P)
    (prepend_row (-91) [12, 0, 0, 0, 0, 0, 0, 0] 2 (r775 P)
    (prepend_row 14 [13, 0, 0, 0, 0, 0, 0, 0] 1 (r777 P)
    (prepend_row (-1) [14, 0, 0, 0, 0, 0, 0, 0] 0 (r778 P)
    (done_row P)))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0] 14) t
  exact u

private theorem r781 : Row P [0, 1, 2, 2, 2, 2, 2, 2, 2] 0
    ⟨840, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 2, 2, 2, 2, 2, 2, 2] 0 (r545 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 2, 2, 2, 2, 2, 2, 2] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r782 : Row P [0, 0, 2, 2, 2, 2, 2, 2, 2] 1
    ⟨6720, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 2, 2, 2] 1 (r546 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 2, 2, 2] 1 (r546 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 2, 2, 2] 1 (r546 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 2, 2, 2] 1 (r546 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 1, 2, 2] 1 (r546 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 1, 2] 1 (r546 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 2, 1] 1 (r546 P)
    (prepend_row 1 [1, 0, 2, 2, 2, 2, 2, 2, 2] 0 (r781 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 2, 2, 2] 1) t
  exact u

private theorem r783 : Row P [0, 0, 2, 2, 2, 2, 2, 2, 3] 0
    ⟨136, 2970, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 2, 2, 3] 0 (r548 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 2, 2, 3] 0 (r548 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 2, 2, 3] 0 (r548 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 2, 2, 3] 0 (r548 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 1, 2, 3] 0 (r548 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 1, 3] 0 (r548 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 2, 2] 0 (r545 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 2, 2, 3] 0) t
  exact u

private theorem r784 : Row P [0, 0, 1, 2, 2, 2, 2, 2, 2] 2
    ⟨92312, -38610, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 2, 2, 2, 2, 2, 2] 2 (r547 P)
    (prepend_row 2 [2, 0, 0, 2, 2, 2, 2, 2, 2] 1 (r782 P)
    (prepend_row (-1) [3, 0, 0, 2, 2, 2, 2, 2, 2] 0 (r783 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 2, 2] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r785 : Row P [0, 0, 0, 2, 2, 2, 2, 2, 2] 3
    ⟨789640, -801000, 115200,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2, 2] 3 (r551 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2, 2] 3 (r551 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2, 2] 3 (r551 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2, 2] 3 (r551 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1, 2] 3 (r551 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 1] 3 (r551 P)
    (prepend_row 3 [1, 0, 0, 2, 2, 2, 2, 2, 2] 2 (r784 P)
    (prepend_row (-3) [2, 0, 0, 2, 2, 2, 2, 2, 2] 1 (r782 P)
    (prepend_row 1 [3, 0, 0, 2, 2, 2, 2, 2, 2] 0 (r783 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2, 2] 3) t
  exact u

private theorem r786 : Row P [0, 0, 1, 2, 2, 2, 2, 2, 3] 1
    ⟨1768, 38610, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 2, 2, 2, 2, 2, 3] 1 (r549 P)
    (prepend_row 1 [2, 0, 0, 2, 2, 2, 2, 2, 3] 0 (r783 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 2, 3] 1) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r787 : Row P [0, 0, 0, 2, 2, 2, 2, 2, 3] 2
    ⟨18704, 254130, 0,
    -57600, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2, 3] 2 (r554 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2, 3] 2 (r554 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2, 3] 2 (r554 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2, 3] 2 (r554 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1, 3] 2 (r554 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 2] 2 (r547 P)
    (prepend_row 2 [1, 0, 0, 2, 2, 2, 2, 2, 3] 1 (r786 P)
    (prepend_row (-1) [2, 0, 0, 2, 2, 2, 2, 2, 3] 0 (r783 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2, 3] 2) t
  exact u

private theorem r788 : Row P [0, 0, 1, 2, 2, 2, 2, 2, 4] 0
    ⟨12, 1140, 19200,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 2, 2, 2, 2, 2, 4] 0 (r550 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 2, 4] 0) t
  exact u

private theorem r789 : Row P [0, 0, 0, 2, 2, 2, 2, 2, 4] 1
    ⟨208, 9810, 115200,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2, 4] 1 (r556 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2, 4] 1 (r556 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2, 4] 1 (r556 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2, 4] 1 (r556 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1, 4] 1 (r556 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 3] 1 (r549 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 2, 2, 2, 4] 0 (r788 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2, 4] 1) t
  exact u

private theorem r790 : Row P [0, 0, 0, 2, 2, 2, 2, 2, 5] 0
    ⟨1, 150, 5340,
    0, 41580, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2, 5] 0 (r558 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2, 5] 0 (r558 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2, 5] 0 (r558 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2, 5] 0 (r558 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1, 5] 0 (r558 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 4] 0 (r550 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2, 5] 0) t
  exact u

private theorem r791 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 2] 4
    ⟨11856979, -23099010, 6381780,
    2419200, -540540, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 2, 2] 4 (r552 P)
    (prepend_row 4 [2, 0, 0, 0, 2, 2, 2, 2, 2] 3 (r785 P)
    (prepend_row (-6) [3, 0, 0, 0, 2, 2, 2, 2, 2] 2 (r787 P)
    (prepend_row 4 [4, 0, 0, 0, 2, 2, 2, 2, 2] 1 (r789 P)
    (prepend_row (-1) [5, 0, 0, 0, 2, 2, 2, 2, 2] 0 (r790 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 2] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r792 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 2] 5
    ⟨105545021, -284187890, 106369820,
    69917400, -16021260, -10810800,
    691200, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 2] 5 (r561 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 2] 5 (r561 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 2] 5 (r561 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 2] 5 (r561 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 1] 5 (r561 P)
    (prepend_row 5 [1, 0, 0, 0, 2, 2, 2, 2, 2] 4 (r791 P)
    (prepend_row (-10) [2, 0, 0, 0, 2, 2, 2, 2, 2] 3 (r785 P)
    (prepend_row 10 [3, 0, 0, 0, 2, 2, 2, 2, 2] 2 (r787 P)
    (prepend_row (-5) [4, 0, 0, 0, 2, 2, 2, 2, 2] 1 (r789 P)
    (prepend_row 1 [5, 0, 0, 0, 2, 2, 2, 2, 2] 0 (r790 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 2] 5) t
  exact u

private theorem r793 : Row P [0, 0, 1, 2, 2, 2, 2, 3, 3] 0
    ⟨24, 2040, 0,
    11520, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 2, 2, 2, 2, 3, 3] 0 (r553 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 3, 3] 0) t
  exact u

private theorem r794 : Row P [0, 0, 0, 2, 2, 2, 2, 3, 3] 1
    ⟨392, 16140, 0,
    57600, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 3, 3] 1 (r563 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 3, 3] 1 (r563 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 3, 3] 1 (r563 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 3, 3] 1 (r563 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 3] 1 (r549 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 3, 2] 1 (r549 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 2, 2, 3, 3] 0 (r793 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 3, 3] 1) t
  exact u

private theorem r795 : Row P [0, 0, 0, 2, 2, 2, 2, 3, 4] 0
    ⟨3, 397, 4196,
    3204, 0, 16632,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 3, 4] 0 (r565 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 3, 4] 0 (r565 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 3, 4] 0 (r565 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 3, 4] 0 (r565 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 4] 0 (r550 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 3, 3] 0 (r553 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 3, 4] 0) t
  exact u

private theorem r796 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 3] 3
    ⟨270015, 3381331, 54548,
    -2377548, 0, 216216,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 2, 3] 3 (r555 P)
    (prepend_row 3 [2, 0, 0, 0, 2, 2, 2, 2, 3] 2 (r787 P)
    (prepend_row (-3) [3, 0, 0, 0, 2, 2, 2, 2, 3] 1 (r794 P)
    (prepend_row 1 [4, 0, 0, 0, 2, 2, 2, 2, 3] 0 (r795 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 3] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r797 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 3] 4
    ⟨2719160, 21516589, 1533248,
    -26357724, -131148, 4246344,
    0, 648648, -138240,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 3] 4 (r568 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 3] 4 (r568 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 3] 4 (r568 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 3] 4 (r568 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2] 4 (r552 P)
    (prepend_row 4 [1, 0, 0, 0, 2, 2, 2, 2, 3] 3 (r796 P)
    (prepend_row (-6) [2, 0, 0, 0, 2, 2, 2, 2, 3] 2 (r787 P)
    (prepend_row 4 [3, 0, 0, 0, 2, 2, 2, 2, 3] 1 (r794 P)
    (prepend_row (-1) [4, 0, 0, 0, 2, 2, 2, 2, 3] 0 (r795 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 3] 4) t
  exact u

private theorem r798 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 4] 2
    ⟨2873, 132179, 1558252,
    -41652, 0, -216216,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 2, 4] 2 (r557 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 2, 2, 2, 4] 1 (r789 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 2, 2, 2, 4] 0 (r795 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 4] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r799 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 4] 3
    ⟨37101, 1077467, 10142716,
    -783396, 0, -3087288,
    0, 0, 0,
    138240, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 4] 3 (r571 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 4] 3 (r571 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 4] 3 (r571 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 4] 3 (r571 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 3] 3 (r555 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 2, 2, 2, 4] 2 (r798 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 2, 2, 2, 4] 1 (r789 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 2, 2, 2, 4] 0 (r795 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 4] 3) t
  exact u

private theorem r800 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 5] 1
    ⟨13, 1950, 69420,
    0, 540540, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 2, 5] 1 (r559 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 2, 2, 5] 0 (r790 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 5] 1) t
  exact u

private theorem r801 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 5] 2
    ⟨282, 20771, 513208,
    -7092, 3112092, -77976,
    0, 0, -138240,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 5] 2 (r573 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 5] 2 (r573 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 5] 2 (r573 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 5] 2 (r573 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 4] 2 (r557 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 2, 2, 5] 1 (r800 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 2, 2, 5] 0 (r790 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 5] 2) t
  exact u

private theorem r802 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 6] 0
    ⟨0, 12, 1296,
    0, 30672, 0,
    138240, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 2, 6] 0 (r560 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 6] 0) t
  exact u

private theorem r803 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 6] 1
    ⟨1, 210, 11820,
    0, 194940, 0,
    691200, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 6] 1 (r575 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 6] 1 (r575 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 6] 1 (r575 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 6] 1 (r575 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 5] 1 (r559 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 2, 2, 6] 0 (r802 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 6] 1) t
  exact u

private theorem r804 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 7] 0
    ⟨0, 1, 152,
    0, 5724, 0,
    55080, 0, 0,
    0, 83160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 7] 0 (r577 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 7] 0 (r577 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 7] 0 (r577 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 7] 0 (r577 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 6] 0 (r560 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 7] 0) t
  exact u

private theorem r805 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 2] 6
    ⟨1701029514, -6581071053, 3151138464,
    3126624480, -685887372, -934763760,
    57344760, -48648600, 29030400,
    19353600, -1081080⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 2, 2] 6 (r562 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 2, 2, 2, 2] 5 (r792 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 2, 2, 2, 2] 4 (r797 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 2, 2, 2, 2] 3 (r799 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 2, 2, 2, 2] 2 (r801 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 2, 2, 2, 2] 1 (r803 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 2, 2, 2, 2] 0 (r804 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 2] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r806 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 2] 7
    ⟨15603935193, -71409272073, 39088154760,
    45537827580, -10233623700, -18089908200,
    1139742360, -1565373600, 968224320,
    647476200, -37309680⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 2] 7 (r580 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 2] 7 (r580 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 2] 7 (r580 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 1] 7 (r580 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 2, 2, 2, 2] 6 (r805 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 2, 2, 2, 2] 5 (r792 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 2, 2, 2, 2] 4 (r797 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 2, 2, 2, 2] 3 (r799 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 2, 2, 2, 2] 2 (r801 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 2, 2, 2, 2] 1 (r803 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 2, 2, 2, 2] 0 (r804 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 2] 7) t
  exact u

private theorem r807 : Row P [0, 0, 0, 2, 2, 2, 3, 3, 3] 0
    ⟨6, 708, 0,
    7038, 0, 0,
    0, 4158, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 3, 3, 3] 0 (r582 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 3, 3, 3] 0 (r582 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 3, 3, 3] 0 (r582 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 3, 3] 0 (r553 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3, 2, 3] 0 (r553 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 3, 3, 2] 0 (r553 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 3, 3, 3] 0) t
  exact u

private theorem r808 : Row P [0, 0, 0, 1, 2, 2, 2, 3, 3] 2
    ⟨5410, 216756, 0,
    714906, 0, 0,
    0, -54054, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 3, 3] 2 (r564 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 2, 2, 3, 3] 1 (r794 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 2, 2, 3, 3] 0 (r807 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 3, 3] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r809 : Row P [0, 0, 0, 0, 2, 2, 2, 3, 3] 3
    ⟨66668, 1642526, 14080,
    3247326, 0, 92160,
    0, -629154, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 3, 3] 3 (r585 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 3, 3] 3 (r585 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 3, 3] 3 (r585 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 3] 3 (r555 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 2] 3 (r555 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 2, 2, 3, 3] 2 (r808 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 2, 2, 3, 3] 1 (r794 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 2, 2, 3, 3] 0 (r807 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 3, 3] 3) t
  exact u

private theorem r810 : Row P [0, 0, 0, 1, 2, 2, 2, 3, 4] 1
    ⟨39, 5161, 54548,
    41652, 0, 216216,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 3, 4] 1 (r566 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 2, 3, 4] 0 (r795 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 3, 4] 1) t
  exact u

private theorem r811 : Row P [0, 0, 0, 0, 2, 2, 2, 3, 4] 2
    ⟨783, 49821, 373860,
    240606, 0, 988920,
    0, -19494, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 3, 4] 2 (r587 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 3, 4] 2 (r587 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 3, 4] 2 (r587 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 4] 2 (r557 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 3] 2 (r564 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 2, 3, 4] 1 (r810 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 2, 3, 4] 0 (r795 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 3, 4] 2) t
  exact u

private theorem r812 : Row P [0, 0, 0, 1, 2, 2, 2, 3, 5] 0
    ⟨0, 48, 2244,
    972, 22392, 15336,
    0, 0, 34560,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 3, 5] 0 (r567 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 3, 5] 0) t
  exact u

private theorem r813 : Row P [0, 0, 0, 0, 2, 2, 2, 3, 5] 1
    ⟨4, 739, 18512,
    7092, 131148, 77976,
    0, 0, 138240,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 3, 5] 1 (r589 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 3, 5] 1 (r589 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 3, 5] 1 (r589 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 5] 1 (r559 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 4] 1 (r566 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 2, 3, 5] 0 (r812 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 3, 5] 1) t
  exact u

private theorem r814 : Row P [0, 0, 0, 0, 2, 2, 2, 3, 6] 0
    ⟨0, 5, 394,
    114, 8316, 2862,
    32310, 0, 13770,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 3, 6] 0 (r591 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 3, 6] 0 (r591 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 3, 6] 0 (r591 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 6] 0 (r560 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 5] 0 (r567 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 3, 6] 0) t
  exact u

private theorem r815 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 3] 5
    ⟨42422970, 274561725, 54929082,
    -617070918, -9072252, 143838486,
    420030, 45919440, -9497790,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 2, 3] 5 (r569 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 2, 2, 2, 3] 4 (r797 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 2, 2, 2, 3] 3 (r809 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 2, 2, 2, 3] 2 (r811 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 2, 2, 2, 3] 1 (r813 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 2, 2, 2, 3] 0 (r814 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 3] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r816 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 3] 6
    ⟨419914135, 1475963403, 799144230,
    -5299542720, -174524220, 1425205890,
    14038290, 617935500, -128689290,
    3792600, -230400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 3] 6 (r594 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 3] 6 (r594 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 3] 6 (r594 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2] 6 (r562 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 2, 2, 2, 3] 5 (r815 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 2, 2, 2, 3] 4 (r797 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 2, 2, 2, 3] 3 (r809 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 2, 2, 2, 3] 2 (r811 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 2, 2, 2, 3] 1 (r813 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 2, 2, 2, 3] 0 (r814 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 3] 6) t
  exact u

private theorem r817 : Row P [0, 0, 0, 1, 2, 2, 2, 4, 4] 0
    ⟨0, 72, 2136,
    1944, 0, 30672,
    0, 0, 0,
    34560, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 2, 4, 4] 0 (r570 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 4, 4] 0) t
  exact u

private theorem r818 : Row P [0, 0, 0, 0, 2, 2, 2, 4, 4] 1
    ⟨6, 1082, 16936,
    14184, 0, 155952,
    0, 0, 0,
    138240, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 4, 4] 1 (r596 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 4, 4] 1 (r596 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 4, 4] 1 (r596 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 4] 1 (r566 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 4, 3] 1 (r566 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 2, 4, 4] 0 (r817 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 4, 4] 1) t
  exact u

private theorem r819 : Row P [0, 0, 0, 0, 2, 2, 2, 4, 5] 0
    ⟨0, 10, 497,
    342, 3681, 8586,
    0, 0, 13770,
    13770, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 4, 5] 0 (r598 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 4, 5] 0 (r598 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 4, 5] 0 (r598 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 5] 0 (r567 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 4, 4] 0 (r570 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 4, 5] 0) t
  exact u

private theorem r820 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 4] 4
    ⟨560970, 15190140, 147252315,
    -22076874, -47853, -84804786,
    0, 818748, -179010,
    7562430, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 2, 4] 4 (r572 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 2, 2, 2, 4] 3 (r799 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 2, 2, 2, 4] 2 (r811 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 2, 2, 2, 4] 1 (r818 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 2, 2, 2, 4] 0 (r819 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 4] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r821 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 4] 5
    ⟨6446180, 118399960, 1025105783,
    -236404800, -1592415, -743126760,
    74430, 18484200, -4189860,
    88744770, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 4] 5 (r601 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 4] 5 (r601 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 4] 5 (r601 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3] 5 (r569 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 2, 2, 2, 4] 4 (r820 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 2, 2, 2, 4] 3 (r799 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 2, 2, 2, 4] 2 (r811 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 2, 2, 2, 4] 1 (r818 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 2, 2, 2, 4] 0 (r819 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 4] 5) t
  exact u

private theorem r822 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 5] 3
    ⟨4122, 291742, 7204757,
    -293418, 43188237, -3163374,
    0, 0, -5627070,
    179010, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 2, 5] 3 (r574 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 2, 2, 5] 2 (r801 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 2, 2, 5] 1 (r813 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 2, 2, 5] 0 (r819 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 5] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r823 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 5] 4
    ⟨61444, 2762150, 54302086,
    -4224798, 268736418, -34951500,
    0, 170100, -52449660,
    3335580, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 5] 4 (r604 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 5] 4 (r604 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 5] 4 (r604 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 4] 4 (r572 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 2, 2, 5] 3 (r822 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 2, 2, 5] 2 (r801 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 2, 2, 5] 1 (r813 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 2, 2, 5] 0 (r819 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 5] 4) t
  exact u

private theorem r824 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 6] 2
    ⟨14, 2875, 160358,
    -1482, 2621052, -37206,
    9256770, 0, -179010,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 2, 6] 2 (r576 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 2, 2, 6] 1 (r803 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 2, 2, 6] 0 (r814 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 6] 2) t
  exact u

private theorem r825 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 6] 3
    ⟨355, 35538, 1373283,
    -38460, 17363025, -659160,
    51021270, 0, -2481300,
    40770, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 6] 3 (r606 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 6] 3 (r606 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 6] 3 (r606 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 5] 3 (r574 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 2, 2, 6] 2 (r824 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 2, 2, 6] 1 (r803 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 2, 2, 6] 0 (r814 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 6] 3) t
  exact u

private theorem r826 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 7] 1
    ⟨0, 13, 1976,
    0, 74412, 0,
    716040, 0, 0,
    0, 1081080⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 2, 7] 1 (r578 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 2, 2, 7] 0 (r804 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 7] 1) t
  exact u

private theorem r827 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 7] 2
    ⟨1, 269, 21010,
    -150, 543960, -5310,
    4081770, 0, -40770,
    0, 5175000⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 7] 2 (r608 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 7] 2 (r608 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 7] 2 (r608 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 6] 2 (r576 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 2, 2, 7] 1 (r826 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 2, 2, 7] 0 (r804 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 7] 2) t
  exact u

private theorem r828 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 8] 0
    ⟨0, 0, 12,
    0, 1224, 0,
    27000, 0, 0,
    0, 111240⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 2, 8] 0 (r579 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 8] 0) t
  exact u

private theorem r829 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 8] 1
    ⟨0, 1, 200,
    0, 10620, 0,
    163080, 0, 0,
    0, 528120⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 8] 1 (r610 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 8] 1 (r610 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 8] 1 (r610 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 7] 1 (r578 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 2, 8] 0 (r828 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 8] 1) t
  exact u

private theorem r830 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 9] 0
    ⟨0, 0, 1,
    0, 135, 0,
    4230, 0, 0,
    0, 28080⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 9] 0 (r612 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 9] 0 (r612 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 9] 0 (r612 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 8] 0 (r579 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r831 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2] 8
    ⟨267003805320, -1558362767556, 982031318759,
    1433544543900, -309183603615, -733490304120,
    44403660450, -94906463400, 57017860200,
    38243114280, -2121166800⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 2] 8 (r581 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 2, 2, 2] 7 (r806 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 2, 2, 2] 6 (r816 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 2, 2, 2] 5 (r821 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 2, 2, 2] 4 (r823 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 2, 2, 2] 3 (r825 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 2, 2, 2] 2 (r827 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 2, 2, 2] 1 (r829 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 2, 2, 2] 0 (r830 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r832 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2] 9
    ⟨2517924275532, -16216081588665, 11013681457045,
    17238779877816, -3800115972153, -9938540052000,
    615401502462, -1472991367680, 911698714080,
    613374234480, -34849060560⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2] 9 (r615 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2] 9 (r615 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1] 9 (r615 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 2, 2, 2] 8 (r831 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 2, 2, 2] 7 (r806 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 2, 2, 2] 6 (r816 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 2, 2, 2] 5 (r821 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 2, 2, 2] 4 (r823 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 2, 2, 2] 3 (r825 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 2, 2, 2] 2 (r827 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 2, 2, 2] 1 (r829 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 2, 2, 2] 0 (r830 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2] 9) t
  exact u

private theorem r833 : Row P [0, 0, 0, 1, 2, 2, 3, 3, 3] 1
    ⟨78, 9204, 0,
    91494, 0, 0,
    0, 54054, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 3, 3, 3] 1 (r583 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 3, 3, 3] 0 (r807 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 3, 3, 3] 1) t
  exact u

private theorem r834 : Row P [0, 0, 0, 0, 2, 2, 3, 3, 3] 2
    ⟨1464, 81828, 0,
    495648, 0, 0,
    0, 180768, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 3, 3] 2 (r618 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 3, 3] 2 (r618 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 3] 2 (r564 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 2, 3] 2 (r564 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3, 2] 2 (r564 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 3, 3, 3] 1 (r833 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 3, 3, 3] 0 (r807 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 3, 3] 2) t
  exact u

private theorem r835 : Row P [0, 0, 0, 1, 2, 2, 3, 3, 4] 0
    ⟨0, 144, 1896,
    3936, 0, 19632,
    0, 5112, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 2, 3, 3, 4] 0 (r584 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 3, 3, 4] 0) t
  exact u

private theorem r836 : Row P [0, 0, 0, 0, 2, 2, 3, 3, 4] 1
    ⟨12, 1934, 14080,
    25254, 0, 92160,
    0, 19494, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 3, 4] 1 (r620 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 3, 4] 1 (r620 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 4] 1 (r566 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 2, 4] 1 (r566 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3, 3] 1 (r583 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 3, 3, 4] 0 (r835 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 3, 4] 1) t
  exact u

private theorem r837 : Row P [0, 0, 0, 0, 2, 2, 3, 3, 5] 0
    ⟨0, 20, 664,
    644, 5756, 7272,
    0, 954, 12360,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 3, 5] 0 (r622 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 3, 5] 0 (r622 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 5] 0 (r567 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 2, 5] 0 (r567 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3, 4] 0 (r584 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 3, 5] 0) t
  exact u

private theorem r838 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 3] 4
    ⟨1005680, 22920740, 779848,
    32141788, -74828, 5066424,
    0, -16891362, -160680,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 3, 3] 4 (r586 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 2, 2, 3, 3] 3 (r809 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 2, 2, 3, 3] 2 (r834 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 2, 2, 3, 3] 1 (r836 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 2, 2, 3, 3] 0 (r837 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 3] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r839 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 3] 5
    ⟨11133520, 166537470, 14697540,
    75005318, -2402200, 66174300,
    103980, -115743930, -3720540,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 3] 5 (r625 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 3] 5 (r625 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3] 5 (r569 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 2] 5 (r569 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 2, 2, 3, 3] 4 (r838 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 2, 2, 3, 3] 3 (r809 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 2, 2, 3, 3] 2 (r834 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 2, 2, 3, 3] 1 (r836 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 2, 2, 3, 3] 0 (r837 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 3] 5) t
  exact u

private theorem r840 : Row P [0, 0, 0, 0, 2, 2, 3, 4, 4] 0
    ⟨0, 30, 626,
    1082, 0, 10272,
    0, 1908, 0,
    6180, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 4, 4] 0 (r627 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 4, 4] 0 (r627 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 4, 4] 0 (r570 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3, 4] 0 (r584 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 4, 3] 0 (r584 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 4, 4] 0) t
  exact u

private theorem r841 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 4] 3
    ⟨11421, 695487, 5235878,
    2941298, 0, 12479016,
    0, -793944, 0,
    80340, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 3, 4] 3 (r588 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 2, 3, 4] 2 (r811 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 2, 3, 4] 1 (r836 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 2, 3, 4] 0 (r840 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 4] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r842 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 4] 4
    ⟨159950, 6060330, 37262749,
    14787704, -13685, 57606606,
    0, -6893730, -47250,
    1481010, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 4] 4 (r630 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 4] 4 (r630 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 4] 4 (r572 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3] 4 (r586 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 2, 3, 4] 3 (r841 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 2, 3, 4] 2 (r811 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 2, 3, 4] 1 (r836 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 2, 3, 4] 0 (r840 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 4] 4) t
  exact u

private theorem r843 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 5] 2
    ⟨56, 10086, 250536,
    90916, 1761244, 997128,
    0, -12402, 1774680,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 3, 5] 2 (r590 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 2, 3, 5] 1 (r813 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 2, 3, 5] 0 (r837 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 5] 2) t
  exact u

private theorem r844 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 5] 3
    ⟨1301, 112479, 1986671,
    571234, 10976945, 4985154,
    0, -164790, 7448490,
    36030, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 5] 3 (r632 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 5] 3 (r632 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 5] 3 (r574 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 4] 3 (r588 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 2, 3, 5] 2 (r843 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 2, 3, 5] 1 (r813 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 2, 3, 5] 0 (r837 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 5] 3) t
  exact u

private theorem r845 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 6] 1
    ⟨0, 65, 5122,
    1482, 108108, 37206,
    420030, 0, 179010,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 3, 6] 1 (r592 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 2, 3, 6] 0 (r814 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 6] 1) t
  exact u

private theorem r846 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 6] 2
    ⟨5, 1179, 49080,
    11932, 726820, 206700,
    2267340, -1770, 782220,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 6] 2 (r634 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 6] 2 (r634 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 6] 2 (r576 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 5] 2 (r590 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 2, 3, 6] 1 (r845 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 2, 3, 6] 0 (r814 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 6] 2) t
  exact u

private theorem r847 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 7] 0
    ⟨0, 0, 48,
    12, 3000, 816,
    34080, 0, 9000,
    0, 49080⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 3, 7] 0 (r593 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 7] 0) t
  exact u

private theorem r848 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 7] 1
    ⟨0, 6, 690,
    150, 23040, 5310,
    189630, 0, 40770,
    0, 230400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 7] 1 (r636 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 7] 1 (r636 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 7] 1 (r578 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 6] 1 (r592 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 3, 7] 0 (r847 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 7] 1) t
  exact u

private theorem r849 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 8] 0
    ⟨0, 0, 5,
    1, 440, 90,
    7950, 0, 1410,
    0, 24360⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 8] 0 (r638 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 8] 0 (r638 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 8] 0 (r579 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 7] 0 (r593 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r850 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 3] 7
    ⟨6976983685, 13827595677, 21291836295,
    -104642152749, -5969881350, 31980333330,
    697915290, 21067769520, -4003556070,
    380568300, -22262520⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 3] 7 (r595 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 2, 2, 3] 6 (r816 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 2, 2, 3] 5 (r839 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 2, 2, 3] 4 (r842 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 2, 2, 3] 3 (r844 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 2, 2, 3] 2 (r846 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 2, 2, 3] 1 (r848 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 2, 2, 3] 0 (r849 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 3] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r851 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 3] 8
    ⟨69011963888, -2643215288, 257423322458,
    -799913895453, -81080085235, 236282277782,
    11237715100, 206875040400, -36396254010,
    7990226160, -478417000⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 3] 8 (r641 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 3] 8 (r641 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2] 8 (r581 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 2, 2, 3] 7 (r850 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 2, 2, 3] 6 (r816 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 2, 2, 3] 5 (r839 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 2, 2, 3] 4 (r842 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 2, 2, 3] 3 (r844 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 2, 2, 3] 2 (r846 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 2, 2, 3] 1 (r848 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 2, 2, 3] 0 (r849 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 3] 8) t
  exact u

private theorem r852 : Row P [0, 0, 0, 0, 1, 2, 2, 4, 4] 2
    ⟨84, 14758, 228966,
    184510, 0, 2049792,
    0, -24804, 0,
    1855020, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 4, 4] 2 (r597 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 2, 4, 4] 1 (r818 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 2, 4, 4] 0 (r840 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 4, 4] 2) t
  exact u

private theorem r853 : Row P [0, 0, 0, 0, 0, 2, 2, 4, 4] 3
    ⟨1920, 160980, 1755180,
    1208040, 0, 10905840,
    0, -329580, 0,
    8572680, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 4, 4] 3 (r644 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 4, 4] 3 (r644 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 4] 3 (r588 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 3] 3 (r588 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 2, 4, 4] 2 (r852 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 2, 4, 4] 1 (r818 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 2, 4, 4] 0 (r840 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 4, 4] 3) t
  exact u

private theorem r854 : Row P [0, 0, 0, 0, 1, 2, 2, 4, 5] 1
    ⟨0, 130, 6461,
    4446, 47853, 111618,
    0, 0, 179010,
    179010, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 4, 5] 1 (r599 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 2, 4, 5] 0 (r819 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 4, 5] 1) t
  exact u

private theorem r855 : Row P [0, 0, 0, 0, 0, 2, 2, 4, 5] 2
    ⟨10, 2281, 59121,
    36464, 308875, 639486,
    0, -5310, 807030,
    818250, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 4, 5] 2 (r646 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 4, 5] 2 (r646 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 5] 2 (r590 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 4] 2 (r597 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 2, 4, 5] 1 (r854 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 2, 4, 5] 0 (r819 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 4, 5] 2) t
  exact u

private theorem r856 : Row P [0, 0, 0, 0, 1, 2, 2, 4, 6] 0
    ⟨0, 0, 84,
    48, 2796, 3264,
    14040, 0, 18000,
    9000, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 4, 6] 0 (r600 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 4, 6] 0) t
  exact u

private theorem r857 : Row P [0, 0, 0, 0, 0, 2, 2, 4, 6] 1
    ⟨0, 15, 1143,
    600, 20385, 21240,
    74430, 0, 81540,
    40770, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 4, 6] 1 (r648 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 4, 6] 1 (r648 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 6] 1 (r592 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 5] 1 (r599 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 4, 6] 0 (r856 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 4, 6] 1) t
  exact u

private theorem r858 : Row P [0, 0, 0, 0, 0, 2, 2, 4, 7] 0
    ⟨0, 0, 11,
    5, 615, 450,
    6540, 0, 4230,
    1410, 7500⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 4, 7] 0 (r650 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 4, 7] 0 (r650 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 7] 0 (r593 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 6] 0 (r600 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 4, 7] 0) t
  exact u

private theorem r859 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 4] 6
    ⟨104302440, 1698904785, 15895017079,
    -5200121705, -67997805, -16254894150,
    6167100, 804321000, -175496130,
    2578714050, -97500⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 4] 6 (r602 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 2, 2, 4] 5 (r821 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 2, 2, 4] 4 (r842 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 2, 2, 4] 3 (r853 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 2, 2, 4] 2 (r855 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 2, 2, 4] 1 (r857 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 2, 2, 4] 0 (r858 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 4] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r860 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 4] 7
    ⟨1135072960, 12586547253, 118038158058,
    -48190556793, -1093238685, -131376816972,
    128044110, 9446458140, -2085976380,
    23772192630, -3607680⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 4] 7 (r653 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 4] 7 (r653 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3] 7 (r595 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 2, 2, 4] 6 (r859 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 2, 2, 4] 5 (r821 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 2, 2, 4] 4 (r842 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 2, 2, 4] 3 (r853 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 2, 2, 4] 2 (r855 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 2, 2, 4] 1 (r857 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 2, 2, 4] 0 (r858 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 4] 7) t
  exact u

private theorem r861 : Row P [0, 0, 0, 0, 1, 2, 2, 5, 5] 0
    ⟨0, 0, 96,
    72, 1800, 4896,
    0, 0, 18000,
    18000, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 2, 5, 5] 0 (r603 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 5, 5] 0) t
  exact u

private theorem r862 : Row P [0, 0, 0, 0, 0, 2, 2, 5, 5] 1
    ⟨0, 20, 1282,
    900, 12762, 31860,
    0, 0, 81540,
    81540, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 5, 5] 1 (r655 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 5, 5] 1 (r655 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 5] 1 (r599 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 5, 4] 1 (r599 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 5, 5] 0 (r861 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 5, 5] 1) t
  exact u

private theorem r863 : Row P [0, 0, 0, 0, 0, 2, 2, 5, 6] 0
    ⟨0, 0, 15,
    10, 493, 900,
    1962, 0, 5640,
    4230, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 5, 6] 0 (r657 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 5, 6] 0 (r657 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 6] 0 (r600 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 5, 5] 0 (r603 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 5, 6] 0) t
  exact u

private theorem r864 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 5] 5
    ⟨969910, 40618750, 812688715,
    -102010660, 3956514069, -832553460,
    25506, 12014100, -1261728480,
    117444990, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 5] 5 (r605 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 2, 2, 5] 4 (r823 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 2, 2, 5] 3 (r844 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 2, 2, 5] 2 (r855 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 2, 2, 5] 1 (r862 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 2, 2, 5] 0 (r863 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 5] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r865 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 5] 6
    ⟨12332260, 359754510, 6310246434,
    -1098304425, 26347658652, -7417152990,
    892602, 180760860, -9896789070,
    1223224560, -12420⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 5] 6 (r660 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 5] 6 (r660 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4] 6 (r602 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 2, 2, 5] 5 (r864 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 2, 2, 5] 4 (r823 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 2, 2, 5] 3 (r844 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 2, 2, 5] 2 (r855 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 2, 2, 5] 1 (r862 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 2, 2, 5] 0 (r863 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 5] 6) t
  exact u

private theorem r866 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 6] 4
    ⟨5470, 519690, 19956693,
    -1092634, 248090951, -18390060,
    724063734, 74340, -69365760,
    2228130, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 6] 4 (r607 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 2, 2, 6] 3 (r825 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 2, 2, 6] 2 (r846 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 2, 2, 6] 1 (r857 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 2, 2, 6] 0 (r863 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 6] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r867 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 6] 5
    ⟨90490, 5487525, 167821740,
    -14548220, 1719565156, -188719680,
    4342303392, 1848000, -597498240,
    28700220, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 6] 5 (r663 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 6] 5 (r663 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 5] 5 (r605 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 2, 2, 6] 4 (r866 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 2, 2, 6] 3 (r825 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 2, 2, 6] 2 (r846 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 2, 2, 6] 1 (r857 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 2, 2, 6] 0 (r863 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 6] 5) t
  exact u

private theorem r868 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 7] 3
    ⟨15, 3873, 296663,
    -6235, 7545315, -217170,
    56191560, 0, -1657350,
    18330, 71501700⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 7] 3 (r609 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 2, 2, 7] 2 (r827 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 2, 2, 7] 1 (r848 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 2, 2, 7] 0 (r858 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 7] 3) t
  exact u

private theorem r869 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 7] 4
    ⟨424, 53190, 2830582,
    -119733, 55534808, -2837550,
    343136154, 8820, -16940910,
    373560, 380927580⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 7] 4 (r665 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 7] 4 (r665 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 6] 4 (r607 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 2, 2, 7] 3 (r868 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 2, 2, 7] 2 (r827 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 2, 2, 7] 1 (r848 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 2, 2, 7] 0 (r858 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 7] 4) t
  exact u

private theorem r870 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 8] 2
    ⟨0, 14, 2735,
    -13, 142960, -1170,
    2179770, 0, -18330,
    0, 7077000⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 8] 2 (r611 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 2, 8] 1 (r829 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 2, 8] 0 (r849 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 8] 2) t
  exact u

private theorem r871 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 8] 3
    ⟨1, 324, 32461,
    -561, 1159235, -25776,
    13720530, 0, -277800,
    2370, 37300740⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 8] 3 (r667 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 8] 3 (r667 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 7] 3 (r609 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 2, 8] 2 (r870 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 2, 8] 1 (r829 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 2, 8] 0 (r849 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 8] 3) t
  exact u

private theorem r872 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 9] 1
    ⟨0, 0, 13,
    0, 1755, 0,
    54990, 0, 0,
    0, 365040⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 9] 1 (r613 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 2, 9] 0 (r830 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 9] 1) t
  exact u

private theorem r873 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 9] 2
    ⟨0, 1, 246,
    -1, 16945, -114,
    365340, 0, -2370,
    0, 1902000⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 9] 2 (r669 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 9] 2 (r669 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 8] 2 (r611 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 2, 9] 1 (r872 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 2, 9] 0 (r830 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 9] 2) t
  exact u

private theorem r874 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 10] 0
    ⟨0, 0, 0,
    0, 12, 0,
    960, 0, 0,
    0, 13080⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 2, 10] 0 (r614 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 10] 0) t
  exact u

private theorem r875 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 10] 1
    ⟨0, 0, 1,
    0, 171, 0,
    7110, 0, 0,
    0, 67320⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 10] 1 (r671 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 10] 1 (r671 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 9] 1 (r613 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 2, 10] 0 (r874 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 10] 1) t
  exact u

private theorem r876 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 11] 0
    ⟨0, 0, 0,
    0, 1, 0,
    102, 0, 0,
    0, 1860⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 11] 0 (r673 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 11] 0 (r673 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 10] 0 (r614 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 11] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r877 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2] 10
    ⟨45447202063440, -349830201155175, 260677606596260,
    476351073243990, -100953232788379, -318613024546740,
    18973301857962, -59060168420400, 35503701822540,
    23954077964880, -1310239235580⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 2] 10 (r616 P)
    (prepend_row 10 [2, 0, 0, 0, 0, 0, 0, 2, 2] 9 (r832 P)
    (prepend_row (-45) [3, 0, 0, 0, 0, 0, 0, 2, 2] 8 (r851 P)
    (prepend_row 120 [4, 0, 0, 0, 0, 0, 0, 2, 2] 7 (r860 P)
    (prepend_row (-210) [5, 0, 0, 0, 0, 0, 0, 2, 2] 6 (r865 P)
    (prepend_row 252 [6, 0, 0, 0, 0, 0, 0, 2, 2] 5 (r867 P)
    (prepend_row (-210) [7, 0, 0, 0, 0, 0, 0, 2, 2] 4 (r869 P)
    (prepend_row 120 [8, 0, 0, 0, 0, 0, 0, 2, 2] 3 (r871 P)
    (prepend_row (-45) [9, 0, 0, 0, 0, 0, 0, 2, 2] 2 (r873 P)
    (prepend_row 10 [10, 0, 0, 0, 0, 0, 0, 2, 2] 1 (r875 P)
    (prepend_row (-1) [11, 0, 0, 0, 0, 0, 0, 2, 2] 0 (r876 P)
    (done_row P))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2] 10) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r878 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2] 11
    ⟨440820782522175, -3608396898575645, 2817881490254897,
    5326034713561265, -1150686630301207, -3798697749234080,
    230518861373234, -743064641189640, 457958483334660,
    309914482794840, -17269574257460⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2] 11 (r676 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1] 11 (r676 P)
    (prepend_row 11 [1, 0, 0, 0, 0, 0, 0, 2, 2] 10 (r877 P)
    (prepend_row (-55) [2, 0, 0, 0, 0, 0, 0, 2, 2] 9 (r832 P)
    (prepend_row 165 [3, 0, 0, 0, 0, 0, 0, 2, 2] 8 (r851 P)
    (prepend_row (-330) [4, 0, 0, 0, 0, 0, 0, 2, 2] 7 (r860 P)
    (prepend_row 462 [5, 0, 0, 0, 0, 0, 0, 2, 2] 6 (r865 P)
    (prepend_row (-462) [6, 0, 0, 0, 0, 0, 0, 2, 2] 5 (r867 P)
    (prepend_row 330 [7, 0, 0, 0, 0, 0, 0, 2, 2] 4 (r869 P)
    (prepend_row (-165) [8, 0, 0, 0, 0, 0, 0, 2, 2] 3 (r871 P)
    (prepend_row 55 [9, 0, 0, 0, 0, 0, 0, 2, 2] 2 (r873 P)
    (prepend_row (-11) [10, 0, 0, 0, 0, 0, 0, 2, 2] 1 (r875 P)
    (prepend_row 1 [11, 0, 0, 0, 0, 0, 0, 2, 2] 0 (r876 P)
    (done_row P))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2] 11) t
  exact u

private theorem r879 : Row P [0, 0, 0, 1, 2, 3, 3, 3, 3] 0
    ⟨0, 288, 0,
    7488, 0, 0,
    0, 9408, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 2, 3, 3, 3, 3] 0 (r617 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 3, 3, 3, 3] 0) t
  exact u

private theorem r880 : Row P [0, 0, 0, 0, 2, 3, 3, 3, 3] 1
    ⟨24, 3408, 0,
    43128, 0, 0,
    0, 35448, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 3, 3, 3] 1 (r678 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3, 3] 1 (r583 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 2, 3, 3] 1 (r583 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 2, 3] 1 (r583 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 3, 2] 1 (r583 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 3, 3, 3, 3] 0 (r879 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 3, 3, 3] 1) t
  exact u

private theorem r881 : Row P [0, 0, 0, 0, 2, 3, 3, 3, 4] 0
    ⟨0, 60, 540,
    1905, 0, 6360,
    0, 2865, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 3, 3, 3, 4] 0 (r680 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3, 4] 0 (r584 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 2, 3, 4] 0 (r584 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 2, 4] 0 (r584 P)
    (prepend_row 1 [0, 0, 0, 2, 3, 3, 3, 3] 0 (r617 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 2, 3, 3, 3, 4] 0) t
  exact u

private theorem r882 : Row P [0, 0, 0, 0, 1, 2, 3, 3, 3] 3
    ⟨21312, 1136184, 7020,
    6295029, 0, 82680,
    0, 1791669, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 3, 3, 3] 3 (r619 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 3, 3, 3] 2 (r834 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 3, 3, 3] 1 (r880 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 3, 3, 3] 0 (r881 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 3, 3] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r883 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 3] 4
    ⟨283800, 9275880, 222300,
    32562387, -20580, 1732560,
    0, 3444933, -47880,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 3] 4 (r683 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3] 4 (r586 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 3] 4 (r586 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 2] 4 (r586 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 3, 3, 3] 3 (r882 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 3, 3, 3] 2 (r834 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 3, 3, 3] 1 (r880 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 3, 3, 3] 0 (r881 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 3] 4) t
  exact u

private theorem r884 : Row P [0, 0, 0, 0, 1, 2, 3, 3, 4] 2
    ⟨168, 26296, 190100,
    328791, 0, 1207560,
    0, 235671, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 3, 3, 4] 2 (r621 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 3, 3, 4] 1 (r836 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 3, 3, 4] 0 (r881 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 3, 4] 2) t
  exact u

private theorem r885 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 4] 3
    ⟨3570, 264920, 1398140,
    1986370, 0, 6038880,
    0, 815070, 0,
    15960, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 4] 3 (r686 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 4] 3 (r588 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 4] 3 (r588 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 3] 3 (r619 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 3, 3, 4] 2 (r884 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 3, 3, 4] 1 (r836 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 3, 3, 4] 0 (r881 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 4] 3) t
  exact u

private theorem r886 : Row P [0, 0, 0, 0, 1, 2, 3, 3, 5] 1
    ⟨0, 260, 8632,
    8372, 74828, 94536,
    0, 12402, 160680,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 3, 3, 5] 1 (r623 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 3, 3, 5] 0 (r837 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 3, 5] 1) t
  exact u

private theorem r887 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 5] 2
    ⟨20, 4072, 74180,
    60141, 466200, 496920,
    0, 49233, 710640,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 5] 2 (r688 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 5] 2 (r590 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 5] 2 (r590 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 4] 2 (r621 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 3, 3, 5] 1 (r886 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 3, 3, 5] 0 (r837 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 5] 2) t
  exact u

private theorem r888 : Row P [0, 0, 0, 0, 1, 2, 3, 3, 6] 0
    ⟨0, 0, 144,
    108, 4656, 3552,
    19680, 408, 16080,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 3, 3, 6] 0 (r624 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 3, 6] 0) t
  exact u

private theorem r889 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 6] 1
    ⟨0, 30, 1740,
    1088, 31700, 20100,
    103980, 1770, 72060,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 6] 1 (r690 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 6] 1 (r592 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 6] 1 (r592 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 5] 1 (r623 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 3, 3, 6] 0 (r888 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 6] 1) t
  exact u

private theorem r890 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 7] 0
    ⟨0, 0, 20,
    11, 1020, 520,
    9080, 45, 3720,
    0, 10600⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 7] 0 (r692 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 7] 0 (r593 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 7] 0 (r593 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 6] 0 (r624 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 7] 0) t
  exact u

private theorem r891 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 3] 6
    ⟨179615460, 2338524520, 433723100,
    -822038871, -102554160, 1840874240,
    8616280, -2234181135, -154607520,
    2234400, -137800⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 3, 3] 6 (r626 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 2, 3, 3] 5 (r839 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 2, 3, 3] 4 (r883 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 2, 3, 3] 3 (r885 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 2, 3, 3] 2 (r887 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 2, 3, 3] 1 (r889 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 2, 3, 3] 0 (r890 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 3] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r892 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 3] 7
    ⟨1898033550, 15911124796, 5818282080,
    -20072950052, -1613524740, 17510641800,
    178406680, -12667381551, -1790027440,
    80551100, -5080840⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 3] 7 (r695 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3] 7 (r595 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 2] 7 (r595 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 2, 3, 3] 6 (r891 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 2, 3, 3] 5 (r839 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 2, 3, 3] 4 (r883 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 2, 3, 3] 3 (r885 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 2, 3, 3] 2 (r887 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 2, 3, 3] 1 (r889 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 2, 3, 3] 0 (r890 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 3] 7) t
  exact u

private theorem r893 : Row P [0, 0, 0, 0, 1, 2, 3, 4, 4] 1
    ⟨0, 390, 8138,
    14066, 0, 133536,
    0, 24804, 0,
    80340, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 3, 4, 4] 1 (r628 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 3, 4, 4] 0 (r840 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 4, 4] 1) t
  exact u

private theorem r894 : Row P [0, 0, 0, 0, 0, 2, 3, 4, 4] 2
    ⟨30, 5940, 66890,
    99980, 0, 699600,
    0, 100950, 0,
    363300, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 4, 4] 2 (r697 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 4] 2 (r597 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 4] 2 (r621 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 4, 3] 2 (r621 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 3, 4, 4] 1 (r893 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 3, 4, 4] 0 (r840 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 4, 4] 2) t
  exact u

private theorem r895 : Row P [0, 0, 0, 0, 1, 2, 3, 4, 5] 0
    ⟨0, 0, 192,
    264, 2124, 7392,
    0, 1224, 10560,
    8040, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 3, 4, 5] 0 (r629 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 4, 5] 0) t
  exact u

private theorem r896 : Row P [0, 0, 0, 0, 0, 2, 3, 4, 5] 1
    ⟨0, 60, 2171,
    2596, 13685, 40914,
    0, 5310, 47250,
    36030, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 4, 5] 1 (r699 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 5] 1 (r599 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 5] 1 (r623 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 4, 4] 1 (r628 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 3, 4, 5] 0 (r895 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 4, 5] 1) t
  exact u

private theorem r897 : Row P [0, 0, 0, 0, 0, 2, 3, 4, 6] 0
    ⟨0, 0, 35,
    35, 930, 1437,
    3525, 180, 4875,
    1860, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 4, 6] 0 (r701 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 6] 0 (r600 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 6] 0 (r624 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 4, 5] 0 (r629 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 4, 6] 0) t
  exact u

private theorem r898 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 4] 5
    ⟨2514550, 88144150, 557744985,
    144242735, -945860, 684274701,
    45825, -156468660, -3244125,
    52156680, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 3, 4] 5 (r631 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 2, 3, 4] 4 (r842 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 2, 3, 4] 3 (r885 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 2, 3, 4] 2 (r894 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 2, 3, 4] 1 (r896 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 2, 3, 4] 0 (r897 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 4] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r899 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 4] 6
    ⟨30420600, 725556335, 4162880488,
    344622948, -19382775, 2906069897,
    1597135, -1076918925, -49355625,
    538523250, -22600⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 4] 6 (r704 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4] 6 (r602 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3] 6 (r626 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 2, 3, 4] 5 (r898 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 2, 3, 4] 4 (r842 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 2, 3, 4] 3 (r885 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 2, 3, 4] 2 (r894 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 2, 3, 4] 1 (r896 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 2, 3, 4] 0 (r897 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 4] 6) t
  exact u

private theorem r900 : Row P [0, 0, 0, 0, 0, 2, 3, 5, 5] 0
    ⟨0, 0, 40,
    50, 592, 1992,
    0, 270, 4272,
    3720, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 5, 5] 0 (r706 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 5, 5] 0 (r603 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 4, 5] 0 (r629 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 5, 4] 0 (r629 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 5, 5] 0) t
  exact u

private theorem r901 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 5] 4
    ⟨19976, 1631040, 28757496,
    6717012, 156590424, 60502488,
    0, -4495536, 91163424,
    1969320, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 3, 5] 4 (r633 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 2, 3, 5] 3 (r844 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 2, 3, 5] 2 (r887 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 2, 3, 5] 1 (r896 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 2, 3, 5] 0 (r900 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 5] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r902 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 5] 5
    ⟨307996, 15837440, 228200790,
    33376935, 1036218895, 281193149,
    6699, -35423490, 367354231,
    25135330, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 5] 5 (r709 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 5] 5 (r605 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4] 5 (r631 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 2, 3, 5] 4 (r901 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 2, 3, 5] 3 (r844 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 2, 3, 5] 2 (r887 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 2, 3, 5] 1 (r896 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 2, 3, 5] 0 (r900 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 5] 5) t
  exact u

private theorem r903 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 6] 3
    ⟨75, 16875, 689675,
    150059, 10058490, 2576481,
    31248465, -72000, 9851055,
    24180, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 3, 6] 3 (r635 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 2, 3, 6] 2 (r846 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 2, 3, 6] 1 (r889 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 2, 3, 6] 0 (r897 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 6] 3) t
  exact u

private theorem r904 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 6] 4
    ⟨1926, 208650, 6091506,
    967697, 69680165, 13387095,
    183452241, -691806, 43062069,
    488310, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 6] 4 (r711 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 6] 4 (r607 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 5] 4 (r633 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 2, 3, 6] 3 (r903 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 2, 3, 6] 2 (r846 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 2, 3, 6] 1 (r889 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 2, 3, 6] 0 (r897 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 6] 4) t
  exact u

private theorem r905 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 7] 2
    ⟨0, 84, 9400,
    1957, 309300, 67580,
    2536780, -585, 522420,
    0, 3087800⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 3, 7] 2 (r637 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 3, 7] 1 (r848 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 3, 7] 0 (r890 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 7] 2) t
  exact u

private theorem r906 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 7] 3
    ⟨6, 1694, 100306,
    16449, 2305785, 394279,
    15127265, -8535, 2402565,
    4110, 16121200⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 7] 3 (r713 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 7] 3 (r609 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 6] 3 (r635 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 3, 7] 2 (r905 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 3, 7] 1 (r848 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 3, 7] 0 (r890 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 7] 3) t
  exact u

private theorem r907 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 8] 1
    ⟨0, 0, 65,
    13, 5720, 1170,
    103350, 0, 18330,
    0, 316680⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 3, 8] 1 (r639 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 3, 8] 0 (r849 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 8] 1) t
  exact u

private theorem r908 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 8] 2
    ⟨0, 7, 1055,
    176, 48680, 8000,
    632740, -57, 87540,
    0, 1634600⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 8] 2 (r715 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 8] 2 (r611 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 7] 2 (r637 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 3, 8] 1 (r907 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 3, 8] 0 (r849 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 8] 2) t
  exact u

private theorem r909 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 9] 0
    ⟨0, 0, 0,
    0, 60, 12,
    2760, 0, 480,
    0, 16920⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 3, 9] 0 (r640 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 9] 0) t
  exact u

private theorem r910 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 9] 1
    ⟨0, 0, 6,
    1, 695, 114,
    17700, 0, 2370,
    0, 86280⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 9] 1 (r717 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 9] 1 (r613 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 8] 1 (r639 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 3, 9] 0 (r909 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 9] 1) t
  exact u

private theorem r911 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 10] 0
    ⟨0, 0, 0,
    0, 6, 1,
    365, 0, 51,
    0, 3160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 10] 0 (r719 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 10] 0 (r614 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 9] 0 (r640 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r912 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3] 9
    ⟨1211243540220, -1863480332700, 6209991066888,
    -14029533128394, -2259154065972, 3659317162549,
    379119964229, 5591770356312, -802101814761,
    363752376120, -20974152440⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 3] 9 (r642 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 0, 2, 3] 8 (r851 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 0, 2, 3] 7 (r892 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 0, 2, 3] 6 (r899 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 0, 2, 3] 5 (r902 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 0, 2, 3] 4 (r904 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 0, 2, 3] 3 (r906 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 0, 2, 3] 2 (r908 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 0, 2, 3] 1 (r910 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 0, 2, 3] 0 (r911 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r913 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3] 10
    ⟨12102500480616, -35926093460160, 69844634280715,
    -93313951763330, -27034538414681, 12193040484967,
    4924055513573, 48921739393590, -5240782792539,
    5248283131560, -308045501960⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3] 10 (r722 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2] 10 (r616 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 0, 2, 3] 9 (r912 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 0, 2, 3] 8 (r851 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 0, 2, 3] 7 (r892 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 0, 2, 3] 6 (r899 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 0, 2, 3] 5 (r902 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 0, 2, 3] 4 (r904 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 0, 2, 3] 3 (r906 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 0, 2, 3] 2 (r908 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 0, 2, 3] 1 (r910 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 0, 2, 3] 0 (r911 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3] 10) t
  exact u

private theorem r914 : Row P [0, 0, 0, 0, 1, 2, 4, 4, 4] 0
    ⟨0, 0, 216,
    432, 0, 9432,
    0, 2448, 0,
    7560, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 2, 4, 4, 4] 0 (r643 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 4, 4, 4] 0) t
  exact u

private theorem r915 : Row P [0, 0, 0, 0, 0, 2, 4, 4, 4] 1
    ⟨0, 90, 2310,
    4110, 0, 49680,
    0, 10620, 0,
    33660, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 4, 4, 4] 1 (r724 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 4, 4] 1 (r628 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 3, 4] 1 (r628 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 4, 3] 1 (r628 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 4, 4, 4] 0 (r914 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 4, 4, 4] 1) t
  exact u

private theorem r916 : Row P [0, 0, 0, 0, 0, 2, 4, 4, 5] 0
    ⟨0, 0, 50,
    80, 420, 2502,
    0, 540, 2310,
    2586, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 4, 4, 5] 0 (r726 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 4, 5] 0 (r629 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 3, 5] 0 (r629 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 4, 4, 4] 0 (r643 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 4, 4, 5] 0) t
  exact u

private theorem r917 : Row P [0, 0, 0, 0, 0, 1, 2, 4, 4] 4
    ⟨29460, 2329800, 25365250,
    15292840, -5460, 147064914,
    0, -9095400, -30030,
    123217062, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 4, 4] 4 (r645 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 2, 4, 4] 3 (r853 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 2, 4, 4] 2 (r894 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 2, 4, 4] 1 (r915 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 2, 4, 4] 0 (r916 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 4, 4] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r918 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 4] 5
    ⟨447760, 22170650, 195872160,
    90572940, -188810, 821217756,
    8610, -73427460, -757620,
    646373658, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 4] 5 (r729 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4] 5 (r631 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 3] 5 (r631 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 2, 4, 4] 4 (r917 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 2, 4, 4] 3 (r853 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 2, 4, 4] 2 (r894 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 2, 4, 4] 1 (r915 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 2, 4, 4] 0 (r916 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 4] 5) t
  exact u

private theorem r919 : Row P [0, 0, 0, 0, 0, 1, 2, 4, 5] 3
    ⟨150, 32595, 828848,
    477908, 4269090, 8520138,
    0, -216000, 10859730,
    11334558, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 4, 5] 3 (r647 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 2, 4, 5] 2 (r855 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 2, 4, 5] 1 (r896 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 2, 4, 5] 0 (r916 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 4, 5] 3) t
  exact u

private theorem r920 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 5] 4
    ⟨3761, 390882, 7044030,
    3400677, 28630848, 49967028,
    0, -2104650, 53301924,
    58275648, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 5] 4 (r732 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 5] 4 (r633 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 4] 4 (r645 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 2, 4, 5] 3 (r919 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 2, 4, 5] 2 (r855 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 2, 4, 5] 1 (r896 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 2, 4, 5] 0 (r916 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 5] 4) t
  exact u

private theorem r921 : Row P [0, 0, 0, 0, 0, 1, 2, 4, 6] 2
    ⟨0, 210, 15547,
    7945, 273300, 278679,
    996195, -2340, 1078185,
    546600, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 4, 6] 2 (r649 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 4, 6] 1 (r857 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 4, 6] 0 (r897 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 4, 6] 2) t
  exact u

private theorem r922 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 6] 3
    ⟨15, 4075, 158348,
    70248, 1955430, 1744248,
    5737830, -34140, 5307180,
    2769858, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 6] 3 (r734 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 6] 3 (r635 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 5] 3 (r647 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 4, 6] 2 (r921 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 4, 6] 1 (r857 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 4, 6] 0 (r897 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 6] 3) t
  exact u

private theorem r923 : Row P [0, 0, 0, 0, 0, 1, 2, 4, 7] 1
    ⟨0, 0, 143,
    65, 7995, 5850,
    85020, 0, 54990,
    18330, 97500⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 4, 7] 1 (r651 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 4, 7] 0 (r858 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 4, 7] 1) t
  exact u

private theorem r924 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 7] 2
    ⟨0, 21, 2196,
    894, 64485, 41261,
    495895, -285, 271155,
    91650, 500300⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 7] 2 (r736 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 7] 2 (r637 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 6] 2 (r649 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 4, 7] 1 (r923 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 4, 7] 0 (r858 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 7] 2) t
  exact u

private theorem r925 : Row P [0, 0, 0, 0, 0, 1, 2, 4, 8] 0
    ⟨0, 0, 0,
    0, 120, 72,
    3660, 0, 1920,
    480, 10380⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 4, 8] 0 (r652 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 4, 8] 0) t
  exact u

private theorem r926 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 8] 1
    ⟨0, 0, 16,
    6, 1295, 684,
    21810, 0, 9480,
    2370, 52620⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 8] 1 (r738 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 8] 1 (r639 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 7] 1 (r651 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 4, 8] 0 (r925 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 8] 1) t
  exact u

private theorem r927 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 9] 0
    ⟨0, 0, 0,
    0, 15, 7,
    645, 0, 255,
    51, 2880⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 9] 0 (r740 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 9] 0 (r640 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 8] 0 (r652 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r928 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 4] 8
    ⟨19430426330, 177107597380, 1951472357324,
    -976145583966, -32868324075, -2723746170971,
    4979009575, 287943532380, -60091824195,
    586950275529, -204902800⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 4] 8 (r654 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 0, 2, 4] 7 (r860 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 0, 2, 4] 6 (r899 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 0, 2, 4] 5 (r918 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 0, 2, 4] 4 (r920 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 0, 2, 4] 3 (r922 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 0, 2, 4] 2 (r924 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 0, 2, 4] 1 (r926 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 0, 2, 4] 0 (r927 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 4] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r929 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 4] 9
    ⟨206748954090, 1188296509176, 15453167326470,
    -8572838143779, -425989344291, -22125455084536,
    71419212998, 2858812173000, -589018527846,
    5127197961627, -3549622160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 4] 9 (r743 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3] 9 (r642 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 0, 2, 4] 8 (r928 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 0, 2, 4] 7 (r860 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 0, 2, 4] 6 (r899 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 0, 2, 4] 5 (r918 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 0, 2, 4] 4 (r920 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 0, 2, 4] 3 (r922 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 0, 2, 4] 2 (r924 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 0, 2, 4] 1 (r926 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 0, 2, 4] 0 (r927 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 4] 9) t
  exact u

private theorem r930 : Row P [0, 0, 0, 0, 0, 1, 2, 5, 5] 2
    ⟨0, 280, 17428,
    11950, 170972, 420144,
    0, -3510, 1086024,
    1093200, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 5, 5] 2 (r656 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 5, 5] 1 (r862 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 5, 5] 0 (r900 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 5, 5] 2) t
  exact u

private theorem r931 : Row P [0, 0, 0, 0, 0, 0, 2, 5, 5] 3
    ⟨20, 5382, 174524,
    106554, 1194892, 2656956,
    0, -51210, 5424660,
    5535036, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 5, 5] 3 (r745 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 5] 3 (r647 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 4] 3 (r647 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 5, 5] 2 (r930 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 5, 5] 1 (r862 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 5, 5] 0 (r900 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 5, 5] 3) t
  exact u

private theorem r932 : Row P [0, 0, 0, 0, 0, 1, 2, 5, 6] 1
    ⟨0, 0, 195,
    130, 6409, 11700,
    25506, 0, 73320,
    54990, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 5, 6] 1 (r658 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 5, 6] 0 (r863 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 5, 6] 1) t
  exact u

private theorem r933 : Row P [0, 0, 0, 0, 0, 0, 2, 5, 6] 2
    ⟨0, 35, 2920,
    1795, 50059, 83091,
    144249, -570, 364449,
    274950, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 5, 6] 2 (r747 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 6] 2 (r649 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 5] 2 (r656 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 5, 6] 1 (r932 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 5, 6] 0 (r863 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 5, 6] 2) t
  exact u

private theorem r934 : Row P [0, 0, 0, 0, 0, 1, 2, 5, 7] 0
    ⟨0, 0, 0,
    0, 132, 180,
    2292, 0, 3360,
    1920, 2460⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 5, 7] 0 (r659 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 5, 7] 0) t
  exact u

private theorem r935 : Row P [0, 0, 0, 0, 0, 0, 2, 5, 7] 1
    ⟨0, 0, 26,
    15, 1372, 1710,
    13086, 0, 16590,
    9480, 12420⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 5, 7] 1 (r749 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 7] 1 (r651 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 6] 1 (r658 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 5, 7] 0 (r934 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 5, 7] 1) t
  exact u

private theorem r936 : Row P [0, 0, 0, 0, 0, 0, 2, 5, 8] 0
    ⟨0, 0, 0,
    0, 21, 21,
    606, 0, 561,
    255, 1356⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 5, 8] 0 (r751 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 8] 0 (r652 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 7] 0 (r659 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 5, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r937 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 5] 7
    ⟨206472427, 5445020385, 100139065992,
    -23269636215, 410074147917, -157048055073,
    44304564, 6290309340, -212162852721,
    31965329715, -1199532⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 5] 7 (r661 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 2, 5] 6 (r865 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 2, 5] 5 (r902 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 2, 5] 4 (r920 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 2, 5] 3 (r931 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 2, 5] 2 (r933 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 2, 5] 1 (r935 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 2, 5] 0 (r936 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 5] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r938 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 5] 8
    ⟨2427376700, 46200066304, 807200946412,
    -226758354802, 2905857860184, -1336097997528,
    739862725, 69338121300, -1631340194540,
    293089696690, -27258280⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 5] 8 (r754 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4] 8 (r654 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 2, 5] 7 (r937 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 2, 5] 6 (r865 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 2, 5] 5 (r902 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 2, 5] 4 (r920 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 2, 5] 3 (r931 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 2, 5] 2 (r933 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 2, 5] 1 (r935 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 2, 5] 0 (r936 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 5] 8) t
  exact u

private theorem r939 : Row P [0, 0, 0, 0, 0, 1, 2, 6, 6] 0
    ⟨0, 0, 0,
    0, 120, 240,
    1104, 0, 3840,
    2880, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 2, 6, 6] 0 (r662 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 6, 6] 0) t
  exact u

private theorem r940 : Row P [0, 0, 0, 0, 0, 0, 2, 6, 6] 1
    ⟨0, 0, 30,
    20, 1226, 2280,
    6132, 0, 18960,
    14220, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 6, 6] 1 (r756 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 6] 1 (r658 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 6, 5] 1 (r658 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 6, 6] 0 (r939 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 6, 6] 1) t
  exact u

private theorem r941 : Row P [0, 0, 0, 0, 0, 0, 2, 6, 7] 0
    ⟨0, 0, 0,
    0, 21, 35,
    349, 0, 765,
    510, 260⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 6, 7] 0 (r758 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 7] 0 (r659 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 6, 6] 0 (r662 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 6, 7] 0) t
  exact u

private theorem r942 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 6] 6
    ⟨1486470, 83692475, 2585704870,
    -324851520, 25993243311, -4167858905,
    65186765741, 80446800, -13289577495,
    831574470, -3380⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 6] 6 (r664 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 2, 6] 5 (r867 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 2, 6] 4 (r904 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 2, 6] 3 (r922 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 2, 6] 2 (r933 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 2, 6] 1 (r940 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 2, 6] 0 (r941 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 6] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r943 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 6] 7
    ⟨20416242, 814035530, 21900316368,
    -3560688145, 189019019868, -37946881392,
    421657708331, 1025642520, -105817069106,
    8233412635, -132272⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 6] 7 (r761 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5] 7 (r661 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 2, 6] 6 (r942 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 2, 6] 5 (r867 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 2, 6] 4 (r904 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 2, 6] 3 (r922 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 2, 6] 2 (r933 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 2, 6] 1 (r940 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 2, 6] 0 (r941 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 6] 7) t
  exact u

private theorem r944 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 7] 5
    ⟨6860, 807700, 42480840,
    -2916990, 815571533, -67813305,
    4995907617, 621600, -405978855,
    13131630, 5581108980⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 7] 5 (r666 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 2, 7] 4 (r869 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 2, 7] 3 (r906 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 2, 7] 2 (r924 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 2, 7] 1 (r935 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 2, 7] 0 (r941 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 7] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r945 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 7] 6
    ⟨122310, 9250740, 388808586,
    -37888380, 6155986452, -682105760,
    32596514300, 10073910, -3418861020,
    146674560, 32590024240⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 7] 6 (r764 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 6] 6 (r664 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 2, 7] 5 (r944 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 2, 7] 4 (r869 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 2, 7] 3 (r906 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 2, 7] 2 (r924 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 2, 7] 1 (r935 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 2, 7] 0 (r941 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 7] 6) t
  exact u

private theorem r946 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 8] 4
    ⟨16, 4890, 475706,
    -16128, 16554727, -721329,
    193817922, 2394, -7749573,
    129405, 530245812⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 8] 4 (r668 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 2, 8] 3 (r871 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 2, 8] 2 (r908 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 2, 8] 1 (r926 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 2, 8] 0 (r936 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 8] 4) t
  exact u

private theorem r947 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 8] 5
    ⟨486, 72290, 4923810,
    -278305, 132319677, -8509354,
    1284411687, 63840, -71552642,
    1782445, 3057888708⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 8] 5 (r766 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 7] 5 (r666 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 2, 8] 4 (r946 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 2, 8] 3 (r871 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 2, 8] 2 (r908 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 2, 8] 1 (r926 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 2, 8] 0 (r936 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 8] 5) t
  exact u

private theorem r948 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 9] 3
    ⟨0, 15, 3528,
    -42, 235605, -4697,
    5010585, 0, -96225,
    663, 26237880⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 9] 3 (r670 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 2, 9] 2 (r873 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 2, 9] 1 (r910 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 2, 9] 0 (r927 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 9] 3) t
  exact u

private theorem r949 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 9] 4
    ⟨1, 372, 45280,
    -1313, 2068744, -74144,
    34134009, 210, -1051428,
    14406, 149318232⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 9] 4 (r768 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 8] 4 (r668 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 2, 9] 3 (r948 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 2, 9] 2 (r873 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 2, 9] 1 (r910 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 2, 9] 0 (r927 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 9] 4) t
  exact u

private theorem r950 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 10] 2
    ⟨0, 0, 14,
    0, 2316, -13,
    94795, 0, -663,
    0, 901400⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 10] 2 (r672 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 2, 10] 1 (r875 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 2, 10] 0 (r911 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 10] 2) t
  exact u

private theorem r951 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 10] 3
    ⟨0, 1, 287,
    -3, 24171, -412,
    679490, 0, -10710,
    63, 5058340⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 10] 3 (r770 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 9] 3 (r670 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 2, 10] 2 (r950 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 2, 10] 1 (r875 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 2, 10] 0 (r911 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 10] 3) t
  exact u

private theorem r952 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 11] 1
    ⟨0, 0, 0,
    0, 13, 0,
    1326, 0, 0,
    0, 24180⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 11] 1 (r674 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 2, 11] 0 (r876 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 11] 1) t
  exact u

private theorem r953 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 11] 2
    ⟨0, 0, 1,
    0, 203, -1,
    10549, 0, -63,
    0, 133700⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 11] 2 (r772 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 10] 2 (r672 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 2, 11] 1 (r952 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 2, 11] 0 (r876 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 11] 2) t
  exact u

private theorem r954 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 12] 0
    ⟨0, 0, 0,
    0, 0, 0,
    12, 0, 0,
    0, 540⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 2, 12] 0 (r675 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 12] 0) t
  exact u

private theorem r955 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 12] 1
    ⟨0, 0, 0,
    0, 1, 0,
    126, 0, 0,
    0, 2940⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 12] 1 (r774 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 11] 1 (r674 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 2, 12] 0 (r954 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 12] 1) t
  exact u

private theorem r956 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 13] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 56⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 13] 0 (r776 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 12] 0 (r675 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 13] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r957 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2] 12
    ⟨8359431237592677, -78552994377304700, 65502469569074780,
    139301447850698265, -28971278671764492, -109922491234331468,
    6419378056636833, -25171103827699830, 15066731053677996,
    10223512449270120, -548605279554864⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 2] 12 (r677 P)
    (prepend_row 12 [2, 0, 0, 0, 0, 0, 0, 0, 2] 11 (r878 P)
    (prepend_row (-66) [3, 0, 0, 0, 0, 0, 0, 0, 2] 10 (r913 P)
    (prepend_row 220 [4, 0, 0, 0, 0, 0, 0, 0, 2] 9 (r929 P)
    (prepend_row (-495) [5, 0, 0, 0, 0, 0, 0, 0, 2] 8 (r938 P)
    (prepend_row 792 [6, 0, 0, 0, 0, 0, 0, 0, 2] 7 (r943 P)
    (prepend_row (-924) [7, 0, 0, 0, 0, 0, 0, 0, 2] 6 (r945 P)
    (prepend_row 792 [8, 0, 0, 0, 0, 0, 0, 0, 2] 5 (r947 P)
    (prepend_row (-495) [9, 0, 0, 0, 0, 0, 0, 0, 2] 4 (r949 P)
    (prepend_row 220 [10, 0, 0, 0, 0, 0, 0, 0, 2] 3 (r951 P)
    (prepend_row (-66) [11, 0, 0, 0, 0, 0, 0, 0, 2] 2 (r953 P)
    (prepend_row 12 [12, 0, 0, 0, 0, 0, 0, 0, 2] 1 (r955 P)
    (prepend_row (-1) [13, 0, 0, 0, 0, 0, 0, 0, 2] 0 (r956 P)
    (done_row P))))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2] 12) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r958 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2] 13
    ⟨83520977636146765, -816780835538757518, 702792998858320162,
    1519443264333081659, -321346187477318003, -1246396205527183074,
    73936457852384895, -291882617136730620, 178415081096454280,
    121420024673957152, -6609294861820440⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1] 13 (r779 P)
    (prepend_row 13 [1, 0, 0, 0, 0, 0, 0, 0, 2] 12 (r957 P)
    (prepend_row (-78) [2, 0, 0, 0, 0, 0, 0, 0, 2] 11 (r878 P)
    (prepend_row 286 [3, 0, 0, 0, 0, 0, 0, 0, 2] 10 (r913 P)
    (prepend_row (-715) [4, 0, 0, 0, 0, 0, 0, 0, 2] 9 (r929 P)
    (prepend_row 1287 [5, 0, 0, 0, 0, 0, 0, 0, 2] 8 (r938 P)
    (prepend_row (-1716) [6, 0, 0, 0, 0, 0, 0, 0, 2] 7 (r943 P)
    (prepend_row 1716 [7, 0, 0, 0, 0, 0, 0, 0, 2] 6 (r945 P)
    (prepend_row (-1287) [8, 0, 0, 0, 0, 0, 0, 0, 2] 5 (r947 P)
    (prepend_row 715 [9, 0, 0, 0, 0, 0, 0, 0, 2] 4 (r949 P)
    (prepend_row (-286) [10, 0, 0, 0, 0, 0, 0, 0, 2] 3 (r951 P)
    (prepend_row 78 [11, 0, 0, 0, 0, 0, 0, 0, 2] 2 (r953 P)
    (prepend_row (-13) [12, 0, 0, 0, 0, 0, 0, 0, 2] 1 (r955 P)
    (prepend_row 1 [13, 0, 0, 0, 0, 0, 0, 0, 2] 0 (r956 P)
    (done_row P)))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2] 13) t
  exact u

private theorem r959 : Row P [0, 0, 0, 0, 3, 3, 3, 3, 3] 0
    ⟨0, 120, 0,
    3120, 0, 0,
    0, 3920, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 2, 3, 3, 3, 3] 0 (r617 P)
    (prepend_row 1 [0, 0, 0, 3, 2, 3, 3, 3] 0 (r617 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 2, 3, 3] 0 (r617 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 3, 2, 3] 0 (r617 P)
    (prepend_row 1 [0, 0, 0, 3, 3, 3, 3, 2] 0 (r617 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 3, 3, 3, 3, 3] 0) t
  exact u

private theorem r960 : Row P [0, 0, 0, 0, 1, 3, 3, 3, 3] 2
    ⟨336, 46152, 0,
    563232, 0, 0,
    0, 445312, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 3, 3, 3, 3] 2 (r679 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 3, 3, 3, 3] 1 (r880 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 3, 3, 3, 3] 0 (r959 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 3, 3] 2) t
  exact u

private theorem r961 : Row P [0, 0, 0, 0, 0, 3, 3, 3, 3] 3
    ⟨6600, 428640, 2160,
    3208620, 0, 25440,
    0, 1684460, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 3] 3 (r619 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 3, 3] 3 (r619 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 2, 3] 3 (r619 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 2] 3 (r619 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 3, 3, 3, 3] 2 (r960 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 3, 3, 3, 3] 1 (r880 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 3, 3, 3, 3] 0 (r959 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 3, 3] 3) t
  exact u

private theorem r962 : Row P [0, 0, 0, 0, 1, 3, 3, 3, 4] 1
    ⟨0, 780, 7020,
    24765, 0, 82680,
    0, 37245, 0,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 3, 3, 3, 4] 1 (r681 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 3, 3, 3, 4] 0 (r881 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 3, 4] 1) t
  exact u

private theorem r963 : Row P [0, 0, 0, 0, 0, 3, 3, 3, 4] 2
    ⟨60, 10410, 54120,
    157680, 0, 416400,
    0, 153040, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 4] 2 (r621 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 3, 4] 2 (r621 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 2, 4] 2 (r621 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 3] 2 (r679 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 3, 3, 3, 4] 1 (r962 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 3, 3, 3, 4] 0 (r881 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 3, 4] 2) t
  exact u

private theorem r964 : Row P [0, 0, 0, 0, 1, 3, 3, 3, 5] 0
    ⟨0, 0, 288,
    576, 3312, 6624,
    0, 1740, 10800,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 3, 3, 3, 5] 0 (r682 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 3, 5] 0) t
  exact u

private theorem r965 : Row P [0, 0, 0, 0, 0, 3, 3, 3, 5] 1
    ⟨0, 120, 2820,
    4413, 20580, 34800,
    0, 7467, 47880,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 5] 1 (r623 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 3, 5] 1 (r623 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 2, 5] 1 (r623 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 4] 1 (r681 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 3, 3, 3, 5] 0 (r964 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 3, 5] 1) t
  exact u

private theorem r966 : Row P [0, 0, 0, 0, 0, 3, 3, 3, 6] 0
    ⟨0, 0, 60,
    75, 1440, 1440,
    4920, 247, 4920,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 6] 0 (r624 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 3, 6] 0 (r624 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 2, 6] 0 (r624 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 5] 0 (r682 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 3, 6] 0) t
  exact u

private theorem r967 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 3] 5
    ⟨4446720, 133676100, 7942980,
    380157465, -1421880, 60297120,
    63960, -26978079, -3287640,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 3, 3] 5 (r684 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 3, 3, 3] 4 (r883 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 3, 3, 3] 3 (r961 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 3, 3, 3] 2 (r963 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 3, 3, 3] 1 (r965 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 3, 3, 3] 0 (r966 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 3] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r968 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 3] 6
    ⟨51804480, 1039635870, 124074600,
    1648725894, -28512000, 669357720,
    2223240, -558008574, -49418160,
    478800, -31800⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3] 6 (r626 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 3] 6 (r626 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 2] 6 (r626 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 3, 3, 3] 5 (r967 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 3, 3, 3] 4 (r883 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 3, 3, 3] 3 (r961 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 3, 3, 3] 2 (r963 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 3, 3, 3] 1 (r965 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 3, 3, 3] 0 (r966 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 3] 6) t
  exact u

private theorem r969 : Row P [0, 0, 0, 0, 1, 3, 3, 4, 4] 0
    ⟨0, 0, 288,
    936, 0, 8016,
    0, 2904, 0,
    3600, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 3, 3, 4, 4] 0 (r685 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 4, 4] 0) t
  exact u

private theorem r970 : Row P [0, 0, 0, 0, 0, 3, 3, 4, 4] 1
    ⟨0, 180, 2620,
    6910, 0, 41280,
    0, 12450, 0,
    15960, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 4, 4] 1 (r628 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 4, 4] 1 (r628 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 4] 1 (r681 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 4, 3] 1 (r681 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 3, 3, 4, 4] 0 (r969 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 4, 4] 1) t
  exact u

private theorem r971 : Row P [0, 0, 0, 0, 0, 3, 3, 4, 5] 0
    ⟨0, 0, 80,
    170, 630, 2452,
    0, 591, 2660,
    1640, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 4, 5] 0 (r629 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 4, 5] 0 (r629 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 5] 0 (r682 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 4, 4] 0 (r685 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 4, 5] 0) t
  exact u

private theorem r972 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 4] 4
    ⟨54600, 3808700, 20200960,
    25433550, -8190, 80752604,
    0, 7103757, -34580,
    872440, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 3, 4] 4 (r687 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 3, 3, 4] 3 (r885 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 3, 3, 4] 2 (r963 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 3, 3, 4] 1 (r970 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 3, 3, 4] 0 (r971 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 4] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r973 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 4] 5
    ⟨787360, 34192900, 152204500,
    144366390, -276770, 426298646,
    11970, 7293798, -867470,
    11033860, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4] 5 (r631 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 4] 5 (r631 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3] 5 (r684 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 3, 3, 4] 4 (r972 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 3, 3, 4] 3 (r885 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 3, 3, 4] 2 (r963 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 3, 3, 4] 1 (r970 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 3, 3, 4] 0 (r971 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 4] 5) t
  exact u

private theorem r974 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 5] 3
    ⟨300, 57840, 1037600,
    785174, 6445530, 6546076,
    0, 544569, 9401420,
    21320, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 3, 5] 3 (r689 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 3, 3, 5] 2 (r887 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 3, 3, 5] 1 (r965 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 3, 3, 5] 0 (r971 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 5] 3) t
  exact u

private theorem r975 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 5] 4
    ⟨6952, 642524, 8501288,
    5128320, 42303596, 35480888,
    0, 1711206, 44436136,
    426640, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 5] 4 (r633 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 5] 4 (r633 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 4] 4 (r687 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 3, 3, 5] 3 (r974 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 3, 3, 5] 2 (r887 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 3, 3, 5] 1 (r965 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 3, 3, 5] 0 (r971 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 5] 4) t
  exact u

private theorem r976 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 6] 2
    ⟨0, 420, 23580,
    14257, 425080, 262680,
    1391760, 21569, 944880,
    0, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 3, 6] 2 (r691 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 3, 3, 6] 1 (r889 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 3, 3, 6] 0 (r966 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 6] 2) t
  exact u

private theorem r977 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 6] 3
    ⟨30, 7240, 225470,
    110649, 2935950, 1494826,
    7994070, 84274, 4526870,
    5360, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 6] 3 (r635 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 6] 3 (r635 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 5] 3 (r689 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 3, 3, 6] 2 (r976 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 3, 3, 6] 1 (r889 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 3, 3, 6] 0 (r966 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 6] 3) t
  exact u

private theorem r978 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 7] 1
    ⟨0, 0, 260,
    143, 13260, 6760,
    118040, 585, 48360,
    0, 137800⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 3, 7] 1 (r693 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 3, 3, 7] 0 (r890 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 7] 1) t
  exact u

private theorem r979 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 7] 2
    ⟨0, 42, 3520,
    1566, 99800, 41240,
    687160, 2558, 234240,
    0, 704600⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 7] 2 (r637 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 7] 2 (r637 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 6] 2 (r691 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 3, 3, 7] 1 (r978 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 3, 3, 7] 0 (r890 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 7] 2) t
  exact u

private theorem r980 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 8] 0
    ⟨0, 0, 0,
    0, 240, 120,
    5040, 12, 1680,
    0, 14640⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 3, 8] 0 (r694 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 8] 0) t
  exact u

private theorem r981 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 8] 1
    ⟨0, 0, 30,
    13, 2140, 820,
    30020, 57, 8220,
    0, 73960⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 8] 1 (r639 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 8] 1 (r639 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 7] 1 (r693 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 3, 3, 8] 0 (r980 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 8] 1) t
  exact u

private theorem r982 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 9] 0
    ⟨0, 0, 0,
    0, 30, 12,
    880, 1, 220,
    0, 4040⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 9] 0 (r640 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 9] 0 (r640 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 8] 0 (r694 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r983 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 3] 8
    ⟨32397683920, 212003289400, 145288982160,
    -544112098208, -48521393310, 389859184468,
    6938340400, -189403268473, -50216645980,
    4749323040, -288591400⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 3] 8 (r696 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 0, 3, 3] 7 (r892 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 0, 3, 3] 6 (r968 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 0, 3, 3] 5 (r973 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 0, 3, 3] 4 (r975 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 0, 3, 3] 3 (r977 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 0, 3, 3] 2 (r979 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 0, 3, 3] 1 (r981 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 0, 3, 3] 0 (r982 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 3] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r984 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3] 9
    ⟨336827907864, 1197352526832, 1720598119254,
    -5316409218555, -619864613382, 3210679526810,
    99294457262, -736194538085, -468618786314,
    80649009840, -4984596680⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3] 9 (r642 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2] 9 (r642 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 0, 3, 3] 8 (r983 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 0, 3, 3] 7 (r892 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 0, 3, 3] 6 (r968 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 0, 3, 3] 5 (r973 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 0, 3, 3] 4 (r975 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 0, 3, 3] 3 (r977 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 0, 3, 3] 2 (r979 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 0, 3, 3] 1 (r981 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 0, 3, 3] 0 (r982 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3] 9) t
  exact u

private theorem r985 : Row P [0, 0, 0, 0, 0, 3, 4, 4, 4] 0
    ⟨0, 0, 90,
    270, 0, 2790,
    0, 930, 0,
    1530, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 4, 4, 4] 0 (r643 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 4, 4] 0 (r685 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4, 3, 4] 0 (r685 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 4, 4, 3] 0 (r685 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 4, 4, 4] 0) t
  exact u

private theorem r986 : Row P [0, 0, 0, 0, 0, 1, 3, 4, 4] 3
    ⟨450, 84240, 933780,
    1316640, 0, 9415710,
    0, 1190190, 0,
    5038470, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 4, 4] 3 (r698 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 3, 4, 4] 2 (r894 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 3, 4, 4] 1 (r970 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 3, 4, 4] 0 (r985 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 4, 4] 3) t
  exact u

private theorem r987 : Row P [0, 0, 0, 0, 0, 0, 3, 4, 4] 4
    ⟨10230, 913930, 7392680,
    8682180, -1680, 52403284,
    0, 4388238, -7630,
    25741964, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 4] 4 (r645 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 4] 4 (r687 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 3] 4 (r687 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 3, 4, 4] 3 (r986 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 3, 4, 4] 2 (r894 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 3, 4, 4] 1 (r970 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 3, 4, 4] 0 (r985 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 4, 4] 4) t
  exact u

private theorem r988 : Row P [0, 0, 0, 0, 0, 1, 3, 4, 5] 2
    ⟨0, 840, 29354,
    34134, 183400, 540920,
    0, 66657, 626920,
    483100, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 4, 5] 2 (r700 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 3, 4, 5] 1 (r896 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 3, 4, 5] 0 (r971 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 4, 5] 2) t
  exact u

private theorem r989 : Row P [0, 0, 0, 0, 0, 0, 3, 4, 5] 3
    ⟨60, 13913, 266818,
    264051, 1217370, 3112232,
    0, 281112, 3074050,
    2426176, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 5] 3 (r647 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 5] 3 (r689 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 4] 3 (r698 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 3, 4, 5] 2 (r988 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 3, 4, 5] 1 (r896 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 3, 4, 5] 0 (r971 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 4, 5] 3) t
  exact u

private theorem r990 : Row P [0, 0, 0, 0, 0, 1, 3, 4, 6] 1
    ⟨0, 0, 455,
    455, 12090, 18681,
    45825, 2340, 63375,
    24180, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 4, 6] 1 (r702 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 3, 4, 6] 0 (r897 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 4, 6] 1) t
  exact u

private theorem r991 : Row P [0, 0, 0, 0, 0, 0, 3, 4, 6] 2
    ⟨0, 105, 5754,
    4879, 86020, 112850,
    258090, 10562, 310270,
    119800, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 6] 2 (r649 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 6] 2 (r691 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 5] 2 (r700 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 3, 4, 6] 1 (r990 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 3, 4, 6] 0 (r897 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 4, 6] 2) t
  exact u

private theorem r992 : Row P [0, 0, 0, 0, 0, 1, 3, 4, 7] 0
    ⟨0, 0, 0,
    0, 360, 432,
    4080, 60, 3300,
    840, 4500⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 4, 7] 0 (r703 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 4, 7] 0) t
  exact u

private theorem r993 : Row P [0, 0, 0, 0, 0, 0, 3, 4, 7] 1
    ⟨0, 0, 66,
    51, 2925, 2839,
    23225, 285, 16125,
    4110, 22600⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 7] 1 (r651 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 7] 1 (r693 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 6] 1 (r702 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 3, 4, 7] 0 (r992 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 4, 7] 1) t
  exact u

private theorem r994 : Row P [0, 0, 0, 0, 0, 0, 3, 4, 8] 0
    ⟨0, 0, 0,
    0, 60, 52,
    1065, 6, 575,
    110, 2460⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 8] 0 (r652 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 8] 0 (r694 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 7] 0 (r703 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 4, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r995 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 4] 7
    ⟨506949870, 10798320645, 66456913362,
    -5083206933, -660611340, 26002855470,
    79287515, -20271516894, -1642988495,
    14096873170, -2182820⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 4] 7 (r705 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 3, 4] 6 (r899 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 3, 4] 5 (r973 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 3, 4] 4 (r987 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 3, 4] 3 (r989 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 3, 4] 2 (r991 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 3, 4] 1 (r993 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 3, 4] 0 (r994 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 4] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r996 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 4] 8
    ⟨5730296670, 85211777924, 523741991024,
    -120399139952, -9387977445, 31453173261,
    1319482850, -125051440339, -17952251450,
    128570768963, -49382900⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4] 8 (r654 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3] 8 (r696 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 3, 4] 7 (r995 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 3, 4] 6 (r899 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 3, 4] 5 (r973 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 3, 4] 4 (r987 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 3, 4] 3 (r989 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 3, 4] 2 (r991 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 3, 4] 1 (r993 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 3, 4] 0 (r994 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 4] 8) t
  exact u

private theorem r997 : Row P [0, 0, 0, 0, 0, 1, 3, 5, 5] 1
    ⟨0, 0, 520,
    650, 7696, 25896,
    0, 3510, 55536,
    48360, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 5, 5] 1 (r707 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 3, 5, 5] 0 (r900 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 5, 5] 1) t
  exact u

private theorem r998 : Row P [0, 0, 0, 0, 0, 0, 3, 5, 5] 2
    ⟨0, 140, 6424,
    6952, 53080, 156592,
    0, 15918, 273248,
    239600, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 5] 2 (r656 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 5] 2 (r700 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 5, 4] 2 (r700 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 3, 5, 5] 1 (r997 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 3, 5, 5] 0 (r900 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 5, 5] 2) t
  exact u

private theorem r999 : Row P [0, 0, 0, 0, 0, 1, 3, 5, 6] 0
    ⟨0, 0, 0,
    0, 300, 780,
    1212, 120, 3804,
    2520, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 3, 5, 6] 0 (r708 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 5, 6] 0) t
  exact u

private theorem r1000 : Row P [0, 0, 0, 0, 0, 0, 3, 5, 6] 1
    ⟨0, 0, 90,
    95, 2315, 5109,
    6699, 570, 18591,
    12330, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 6] 1 (r658 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 6] 1 (r702 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 5, 5] 1 (r707 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 3, 5, 6] 0 (r999 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 5, 6] 1) t
  exact u

private theorem r1001 : Row P [0, 0, 0, 0, 0, 0, 3, 5, 7] 0
    ⟨0, 0, 0,
    0, 66, 116,
    632, 15, 872,
    440, 580⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 5, 7] 0 (r659 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 7] 0 (r703 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 5, 6] 0 (r708 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 5, 7] 0) t
  exact u

private theorem r1002 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 5] 6
    ⟨5030928, 238813540, 3506510840,
    252195720, 15642588342, 2815318328,
    554500, -728719095, 3674360148,
    728564640, -7540⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 5] 6 (r710 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 3, 5] 5 (r902 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 3, 5] 4 (r975 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 3, 5] 3 (r989 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 3, 5] 2 (r998 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 3, 5] 1 (r1000 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 3, 5] 0 (r1001 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 5] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1003 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 5] 7
    ⟨65378789, 2165430050, 28440248564,
    -411361811, 109672468941, 7605376863,
    11891173, -5004332739, 7953664718,
    7158685205, -293524⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5] 7 (r661 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4] 7 (r705 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 3, 5] 6 (r1002 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 3, 5] 5 (r902 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 3, 5] 4 (r975 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 3, 5] 3 (r989 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 3, 5] 2 (r998 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 3, 5] 1 (r1000 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 3, 5] 0 (r1001 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 5] 7) t
  exact u

private theorem r1004 : Row P [0, 0, 0, 0, 0, 0, 3, 6, 6] 0
    ⟨0, 0, 0,
    0, 60, 150,
    294, 20, 954,
    660, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 6, 6] 0 (r662 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 5, 6] 0 (r708 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 6, 5] 0 (r708 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 6, 6] 0) t
  exact u

private theorem r1005 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 6] 5
    ⟨31002, 3135740, 90945400,
    10428250, 1021209430, 149865580,
    2675844192, -15812460, 493965932,
    17169080, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 6] 5 (r712 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 3, 6] 4 (r904 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 3, 6] 3 (r977 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 3, 6] 2 (r991 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 3, 6] 1 (r1000 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 3, 6] 0 (r1004 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 6] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1006 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 6] 6
    ⟨512568, 33075140, 785940820,
    41799135, 7366076109, 620959647,
    16940379357, -119320635, 1813844913,
    190280790, -840⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 6] 6 (r664 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5] 6 (r710 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 3, 6] 5 (r1005 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 3, 6] 4 (r904 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 3, 6] 3 (r977 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 3, 6] 2 (r991 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 3, 6] 1 (r1000 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 3, 6] 0 (r1004 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 6] 6) t
  exact u

private theorem r1007 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 7] 4
    ⟨96, 25340, 1459696,
    199452, 32817102, 4688436,
    214096304, -232791, 29236624,
    224440, 229242460⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 7] 4 (r714 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 3, 7] 3 (r906 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 3, 7] 2 (r979 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 3, 7] 1 (r993 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 3, 7] 0 (r1001 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 7] 4) t
  exact u

private theorem r1008 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 7] 5
    ⟨2626, 337040, 13996510,
    1221945, 247147497, 23788411,
    1364513445, -1980975, 126173081,
    3067610, 1311329040⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 7] 5 (r666 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 6] 5 (r712 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 3, 7] 4 (r1007 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 3, 7] 3 (r906 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 3, 7] 2 (r979 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 3, 7] 1 (r993 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 3, 7] 0 (r1001 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 7] 5) t
  exact u

private theorem r1009 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 8] 3
    ⟨0, 105, 15015,
    2289, 673200, 98536,
    8694405, -2316, 1098635,
    1430, 22554060⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 8] 3 (r716 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 3, 8] 2 (r908 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 3, 8] 1 (r981 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 3, 8] 0 (r994 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 8] 3) t
  exact u

private theorem r1010 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 8] 4
    ⟨7, 2249, 173138,
    18985, 5441373, 580587,
    56122157, -23898, 5136412,
    30835, 127330084⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 8] 4 (r668 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 7] 4 (r714 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 3, 8] 3 (r1009 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 3, 8] 2 (r908 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 3, 8] 1 (r981 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 3, 8] 0 (r994 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 8] 4) t
  exact u

private theorem r1011 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 9] 2
    ⟨0, 0, 84,
    14, 9340, 1440,
    236360, -13, 30320,
    0, 1155400⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 9] 2 (r718 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 3, 9] 1 (r910 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 3, 9] 0 (r982 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 9] 2) t
  exact u

private theorem r1012 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 9] 3
    ⟨0, 8, 1463,
    186, 85995, 10067,
    1561210, -203, 148890,
    161, 6432860⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 9] 3 (r670 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 8] 3 (r716 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 3, 9] 2 (r1011 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 3, 9] 1 (r910 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 3, 9] 0 (r982 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 9] 3) t
  exact u

private theorem r1013 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 10] 1
    ⟨0, 0, 0,
    0, 78, 13,
    4745, 0, 663,
    0, 41080⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 10] 1 (r720 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 3, 10] 0 (r911 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 10] 1) t
  exact u

private theorem r1014 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 10] 2
    ⟨0, 0, 7,
    1, 980, 126,
    32690, -1, 3374,
    0, 225400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 10] 2 (r672 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 9] 2 (r718 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 3, 10] 1 (r1013 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 3, 10] 0 (r911 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 10] 2) t
  exact u

private theorem r1015 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    72, 0, 12,
    0, 1140⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 3, 11] 0 (r721 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 11] 0) t
  exact u

private theorem r1016 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 11] 1
    ⟨0, 0, 0,
    0, 7, 1,
    539, 0, 63,
    0, 6160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 11] 1 (r674 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 10] 1 (r720 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 3, 11] 0 (r1015 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 11] 1) t
  exact u

private theorem r1017 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 12] 0
    ⟨0, 0, 0,
    0, 0, 0,
    7, 0, 1,
    0, 140⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 12] 0 (r675 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 11] 0 (r721 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 12] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1018 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3] 11
    ⟨223338285217278, -979497887988510, 1626516156091365,
    -1299882121440540, -692937417064354, -270945602079152,
    142702913983105, 1174381477487680, -60280592471317,
    185125265858610, -10465633764460⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 3] 11 (r723 P)
    (prepend_row 11 [2, 0, 0, 0, 0, 0, 0, 0, 3] 10 (r913 P)
    (prepend_row (-55) [3, 0, 0, 0, 0, 0, 0, 0, 3] 9 (r984 P)
    (prepend_row 165 [4, 0, 0, 0, 0, 0, 0, 0, 3] 8 (r996 P)
    (prepend_row (-330) [5, 0, 0, 0, 0, 0, 0, 0, 3] 7 (r1003 P)
    (prepend_row 462 [6, 0, 0, 0, 0, 0, 0, 0, 3] 6 (r1006 P)
    (prepend_row (-462) [7, 0, 0, 0, 0, 0, 0, 0, 3] 5 (r1008 P)
    (prepend_row 330 [8, 0, 0, 0, 0, 0, 0, 0, 3] 4 (r1010 P)
    (prepend_row (-165) [9, 0, 0, 0, 0, 0, 0, 0, 3] 3 (r1012 P)
    (prepend_row 55 [10, 0, 0, 0, 0, 0, 0, 0, 3] 2 (r1014 P)
    (prepend_row (-11) [11, 0, 0, 0, 0, 0, 0, 0, 3] 1 (r1016 P)
    (prepend_row 1 [12, 0, 0, 0, 0, 0, 0, 0, 3] 0 (r1017 P)
    (done_row P)))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3] 11) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1019 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3] 12
    ⟨2271281975861184, -12315142218957435, 17822913073351936,
    -4633000994451918, -7879055233051368, -8301315774370860,
    1698878633012616, 9624749800345823, 252044890970937,
    2323182566252240, -133116199154148⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2] 12 (r677 P)
    (prepend_row 12 [1, 0, 0, 0, 0, 0, 0, 0, 3] 11 (r1018 P)
    (prepend_row (-66) [2, 0, 0, 0, 0, 0, 0, 0, 3] 10 (r913 P)
    (prepend_row 220 [3, 0, 0, 0, 0, 0, 0, 0, 3] 9 (r984 P)
    (prepend_row (-495) [4, 0, 0, 0, 0, 0, 0, 0, 3] 8 (r996 P)
    (prepend_row 792 [5, 0, 0, 0, 0, 0, 0, 0, 3] 7 (r1003 P)
    (prepend_row (-924) [6, 0, 0, 0, 0, 0, 0, 0, 3] 6 (r1006 P)
    (prepend_row 792 [7, 0, 0, 0, 0, 0, 0, 0, 3] 5 (r1008 P)
    (prepend_row (-495) [8, 0, 0, 0, 0, 0, 0, 0, 3] 4 (r1010 P)
    (prepend_row 220 [9, 0, 0, 0, 0, 0, 0, 0, 3] 3 (r1012 P)
    (prepend_row (-66) [10, 0, 0, 0, 0, 0, 0, 0, 3] 2 (r1014 P)
    (prepend_row 12 [11, 0, 0, 0, 0, 0, 0, 0, 3] 1 (r1016 P)
    (prepend_row (-1) [12, 0, 0, 0, 0, 0, 0, 0, 3] 0 (r1017 P)
    (done_row P))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3] 12) t
  exact u

private theorem r1020 : Row P [0, 0, 0, 0, 0, 1, 4, 4, 4] 2
    ⟨0, 1260, 31170,
    54030, 0, 659250,
    0, 136590, 0,
    451350, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 4, 4, 4] 2 (r725 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 4, 4, 4] 1 (r915 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 4, 4, 4] 0 (r985 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 4, 4] 2) t
  exact u

private theorem r1021 : Row P [0, 0, 0, 0, 0, 0, 4, 4, 4] 3
    ⟨90, 20250, 271890,
    409320, 0, 3690990,
    0, 609780, 0,
    2253330, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 4] 3 (r698 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 3, 4] 3 (r698 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4, 3] 3 (r698 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 4, 4, 4] 2 (r1020 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 4, 4, 4] 1 (r915 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 4, 4, 4] 0 (r985 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 4, 4] 3) t
  exact u

private theorem r1022 : Row P [0, 0, 0, 0, 0, 1, 4, 4, 5] 1
    ⟨0, 0, 650,
    1040, 5460, 32526,
    0, 7020, 30030,
    33618, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 4, 4, 5] 1 (r727 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 4, 4, 5] 0 (r916 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 4, 5] 1) t
  exact u

private theorem r1023 : Row P [0, 0, 0, 0, 0, 0, 4, 4, 5] 2
    ⟨0, 210, 7652,
    10692, 36610, 186364,
    0, 32628, 146930,
    165560, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 5] 2 (r700 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 3, 5] 2 (r700 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4, 4] 2 (r725 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 4, 4, 5] 1 (r1022 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 4, 4, 5] 0 (r916 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 4, 5] 2) t
  exact u

private theorem r1024 : Row P [0, 0, 0, 0, 0, 1, 4, 4, 6] 0
    ⟨0, 0, 0,
    0, 360, 1080,
    1560, 240, 3120,
    1632, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 4, 4, 6] 0 (r728 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 4, 6] 0) t
  exact u

private theorem r1025 : Row P [0, 0, 0, 0, 0, 0, 4, 4, 6] 1
    ⟨0, 0, 120,
    150, 2640, 6456,
    8610, 1140, 15180,
    7938, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 6] 1 (r702 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 3, 6] 1 (r702 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4, 5] 1 (r727 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 4, 4, 6] 0 (r1024 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 4, 6] 1) t
  exact u

private theorem r1026 : Row P [0, 0, 0, 0, 0, 0, 4, 4, 7] 0
    ⟨0, 0, 0,
    0, 90, 162,
    810, 30, 810,
    276, 750⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 7] 0 (r703 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 3, 7] 0 (r703 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4, 6] 0 (r728 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 4, 7] 0) t
  exact u

private theorem r1027 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 4] 6
    ⟨7305030, 333333600, 3008287380,
    1035020700, -8041860, 11343676758,
    712710, -1569772860, -31909110,
    9997714464, -9750⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 4, 4] 6 (r730 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 4, 4] 5 (r918 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 4, 4] 4 (r987 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 4, 4] 3 (r1021 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 4, 4] 2 (r1023 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 4, 4] 1 (r1025 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 4, 4] 0 (r1026 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 4] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1028 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 4] 7
    ⟨93784530, 2966697160, 23904670286,
    4839785076, -133280280, 66016480152,
    15265460, -11434157406, -407117480,
    58859075050, -378980⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4] 7 (r705 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 3] 7 (r705 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 4, 4] 6 (r1027 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 4, 4] 5 (r918 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 4, 4] 4 (r987 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 4, 4] 3 (r1021 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 4, 4] 2 (r1023 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 4, 4] 1 (r1025 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 4, 4] 0 (r1026 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 4] 7) t
  exact u

private theorem r1029 : Row P [0, 0, 0, 0, 0, 1, 4, 5, 5] 0
    ⟨0, 0, 0,
    0, 240, 1440,
    0, 360, 2304,
    2304, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 4, 5, 5] 0 (r731 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 4, 5, 5] 0) t
  exact u

private theorem r1030 : Row P [0, 0, 0, 0, 0, 0, 4, 5, 5] 1
    ⟨0, 0, 140,
    210, 1672, 8436,
    0, 1710, 11196,
    11196, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 5, 5] 1 (r707 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4, 5] 1 (r727 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 5, 4] 1 (r727 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 4, 5, 5] 0 (r1029 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 5, 5] 1) t
  exact u

private theorem r1031 : Row P [0, 0, 0, 0, 0, 0, 4, 5, 6] 0
    ⟨0, 0, 0,
    0, 75, 275,
    231, 60, 769,
    538, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 5, 6] 0 (r708 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4, 6] 0 (r728 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 5, 5] 0 (r731 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 5, 6] 0) t
  exact u

private theorem r1032 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 5] 5
    ⟨60457, 5855260, 104893110,
    43362165, 419031335, 683768335,
    3003, -49497900, 739302677,
    862957334, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 4, 5] 5 (r733 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 4, 5] 4 (r920 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 4, 5] 3 (r989 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 4, 5] 2 (r1023 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 4, 5] 1 (r1030 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 4, 5] 0 (r1031 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 5] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1033 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 5] 6
    ⟨978873, 60107390, 878771110,
    275740605, 2944355421, 4140254363,
    108199, -391190835, 3866790633,
    4933226094, -1330⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5] 6 (r710 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4] 6 (r730 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 4, 5] 5 (r1032 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 4, 5] 4 (r920 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 4, 5] 3 (r989 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 4, 5] 2 (r1023 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 4, 5] 1 (r1030 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 4, 5] 0 (r1031 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 5] 6) t
  exact u

private theorem r1034 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 6] 4
    ⟨240, 60790, 2296700,
    925050, 27778665, 23422933,
    81306897, -945024, 72480743,
    39596654, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 4, 6] 4 (r735 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 4, 6] 3 (r922 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 4, 6] 2 (r991 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 4, 6] 1 (r1025 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 4, 6] 0 (r1031 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 6] 4) t
  exact u

private theorem r1035 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 6] 5
    ⟨6377, 781060, 21202860,
    6932590, 202603800, 147436100,
    504692496, -8291640, 380945572,
    222100606, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 6] 5 (r712 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 5] 5 (r733 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 4, 6] 4 (r1034 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 4, 6] 3 (r922 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 4, 6] 2 (r991 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 4, 6] 1 (r1025 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 4, 6] 0 (r1031 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 6] 5) t
  exact u

private theorem r1036 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 7] 3
    ⟨0, 315, 31158,
    12033, 889470, 544368,
    6821880, -11580, 3642480,
    1267368, 6904050⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 4, 7] 3 (r737 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 4, 7] 2 (r924 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 4, 7] 1 (r993 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 4, 7] 0 (r1026 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 7] 3) t
  exact u

private theorem r1037 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 7] 4
    ⟨21, 6462, 343110,
    110937, 6902889, 3644851,
    42528227, -121335, 19175169,
    6985470, 38778670⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 7] 4 (r714 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 6] 4 (r735 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 4, 7] 3 (r1036 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 4, 7] 2 (r924 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 4, 7] 1 (r993 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 4, 7] 0 (r1026 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 7] 4) t
  exact u

private theorem r1038 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 8] 2
    ⟨0, 0, 224,
    84, 17350, 8900,
    291495, -78, 125245,
    31750, 704700⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 4, 8] 2 (r739 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 4, 8] 1 (r926 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 4, 8] 0 (r994 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 8] 2) t
  exact u

private theorem r1039 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 8] 3
    ⟨0, 28, 3683,
    1176, 151410, 66857,
    1834140, -1218, 659260,
    172066, 3903690⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 8] 3 (r716 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 7] 3 (r737 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 4, 8] 2 (r1038 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 4, 8] 1 (r926 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 4, 8] 0 (r994 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 8] 3) t
  exact u

private theorem r1040 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 9] 1
    ⟨0, 0, 0,
    0, 195, 91,
    8385, 0, 3315,
    663, 37440⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 4, 9] 1 (r741 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 4, 9] 0 (r927 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 9] 1) t
  exact u

private theorem r1041 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 9] 2
    ⟨0, 0, 22,
    7, 2275, 909,
    53690, -7, 17430,
    3535, 204400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 9] 2 (r718 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 8] 2 (r739 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 4, 9] 1 (r1040 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 4, 9] 0 (r927 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 9] 2) t
  exact u

private theorem r1042 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    180, 0, 72,
    12, 1380⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 4, 10] 0 (r742 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 10] 0) t
  exact u

private theorem r1043 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 10] 1
    ⟨0, 0, 0,
    0, 21, 8,
    1190, 0, 378,
    63, 7420⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 10] 1 (r720 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 9] 1 (r741 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 4, 10] 0 (r1042 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 10] 1) t
  exact u

private theorem r1044 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    21, 0, 7,
    1, 210⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 11] 0 (r721 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 10] 0 (r742 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 11] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1045 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4] 10
    ⟨3722329605582, 14670893904660, 271999006495110,
    -167833622066985, -11249524606530, -459920204309930,
    2196723953431, 76177134842130, -14506489257043,
    119988516450881, -133213814230⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 4] 10 (r744 P)
    (prepend_row 10 [2, 0, 0, 0, 0, 0, 0, 0, 4] 9 (r929 P)
    (prepend_row (-45) [3, 0, 0, 0, 0, 0, 0, 0, 4] 8 (r996 P)
    (prepend_row 120 [4, 0, 0, 0, 0, 0, 0, 0, 4] 7 (r1028 P)
    (prepend_row (-210) [5, 0, 0, 0, 0, 0, 0, 0, 4] 6 (r1033 P)
    (prepend_row 252 [6, 0, 0, 0, 0, 0, 0, 0, 4] 5 (r1035 P)
    (prepend_row (-210) [7, 0, 0, 0, 0, 0, 0, 0, 4] 4 (r1037 P)
    (prepend_row 120 [8, 0, 0, 0, 0, 0, 0, 0, 4] 3 (r1039 P)
    (prepend_row (-45) [9, 0, 0, 0, 0, 0, 0, 0, 4] 2 (r1041 P)
    (prepend_row 10 [10, 0, 0, 0, 0, 0, 0, 0, 4] 1 (r1043 P)
    (prepend_row (-1) [11, 0, 0, 0, 0, 0, 0, 0, 4] 0 (r1044 P)
    (done_row P))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4] 10) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1046 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4] 11
    ⟨39473778818628, 64813790122290, 2293945834458245,
    -1441512489883180, -133484768489534, -3876258488407767,
    27443483296488, 714908985534370, -130353168380812,
    1051254919962105, -1830846635730⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3] 11 (r723 P)
    (prepend_row 11 [1, 0, 0, 0, 0, 0, 0, 0, 4] 10 (r1045 P)
    (prepend_row (-55) [2, 0, 0, 0, 0, 0, 0, 0, 4] 9 (r929 P)
    (prepend_row 165 [3, 0, 0, 0, 0, 0, 0, 0, 4] 8 (r996 P)
    (prepend_row (-330) [4, 0, 0, 0, 0, 0, 0, 0, 4] 7 (r1028 P)
    (prepend_row 462 [5, 0, 0, 0, 0, 0, 0, 0, 4] 6 (r1033 P)
    (prepend_row (-462) [6, 0, 0, 0, 0, 0, 0, 0, 4] 5 (r1035 P)
    (prepend_row 330 [7, 0, 0, 0, 0, 0, 0, 0, 4] 4 (r1037 P)
    (prepend_row (-165) [8, 0, 0, 0, 0, 0, 0, 0, 4] 3 (r1039 P)
    (prepend_row 55 [9, 0, 0, 0, 0, 0, 0, 0, 4] 2 (r1041 P)
    (prepend_row (-11) [10, 0, 0, 0, 0, 0, 0, 0, 4] 1 (r1043 P)
    (prepend_row 1 [11, 0, 0, 0, 0, 0, 0, 0, 4] 0 (r1044 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4] 11) t
  exact u

private theorem r1047 : Row P [0, 0, 0, 0, 0, 0, 5, 5, 5] 0
    ⟨0, 0, 0,
    0, 60, 360,
    0, 90, 576,
    576, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 4, 5, 5] 0 (r731 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 5, 4, 5] 0 (r731 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 5, 5, 4] 0 (r731 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 5, 5, 5] 0) t
  exact u

private theorem r1048 : Row P [0, 0, 0, 0, 0, 0, 1, 5, 5] 4
    ⟨320, 80232, 2528176,
    1421280, 16955012, 36267192,
    0, -1420686, 75758496,
    78937728, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 5, 5] 4 (r746 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 5, 5] 3 (r931 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 5, 5] 2 (r998 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 5, 5] 1 (r1030 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 5, 5] 0 (r1047 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 5, 5] 4) t
  exact u

private theorem r1049 : Row P [0, 0, 0, 0, 0, 0, 0, 5, 5] 5
    ⟨8442, 1021720, 23003400,
    10924900, 121297470, 233496130,
    462, -12520830, 410909534,
    440718992, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 5] 5 (r733 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 4] 5 (r733 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 5, 5] 4 (r1048 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 5, 5] 3 (r931 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 5, 5] 2 (r998 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 5, 5] 1 (r1030 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 5, 5] 0 (r1047 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5, 5] 5) t
  exact u

private theorem r1050 : Row P [0, 0, 0, 0, 0, 0, 1, 5, 6] 3
    ⟨0, 525, 41370,
    24360, 689355, 1111997,
    1985865, -23160, 4974775,
    3798334, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 5, 6] 3 (r748 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 5, 6] 2 (r933 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 5, 6] 1 (r1000 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 5, 6] 0 (r1031 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 5, 6] 3) t
  exact u

private theorem r1051 : Row P [0, 0, 0, 0, 0, 0, 0, 5, 6] 4
    ⟨35, 10612, 445438,
    229439, 5212074, 7606522,
    12093690, -243390, 26845070,
    20875400, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 6] 4 (r735 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 5] 4 (r746 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 5, 6] 3 (r1050 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 5, 6] 2 (r933 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 5, 6] 1 (r1000 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 5, 6] 0 (r1031 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5, 6] 4) t
  exact u

private theorem r1052 : Row P [0, 0, 0, 0, 0, 0, 1, 5, 7] 2
    ⟨0, 0, 364,
    210, 18350, 22432,
    174988, -195, 220924,
    127000, 166340⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 5, 7] 2 (r750 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 5, 7] 1 (r935 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 5, 7] 0 (r1001 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 5, 7] 2) t
  exact u

private theorem r1053 : Row P [0, 0, 0, 0, 0, 0, 0, 5, 7] 3
    ⟨0, 56, 5818,
    2982, 155229, 171175,
    1067675, -3045, 1181625,
    687534, 918190⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 7] 3 (r737 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 6] 3 (r748 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 5, 7] 2 (r1052 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 5, 7] 1 (r935 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 5, 7] 0 (r1001 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5, 7] 3) t
  exact u

private theorem r1054 : Row P [0, 0, 0, 0, 0, 0, 1, 5, 8] 1
    ⟨0, 0, 0,
    0, 273, 273,
    7878, 0, 7293,
    3315, 17628⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 5, 8] 1 (r752 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 5, 8] 0 (r936 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 5, 8] 1) t
  exact u

private theorem r1055 : Row P [0, 0, 0, 0, 0, 0, 0, 5, 8] 2
    ⟨0, 0, 42,
    21, 3066, 2751,
    48349, -21, 38648,
    17675, 95900⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 8] 2 (r739 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 7] 2 (r750 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 5, 8] 1 (r1054 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 5, 8] 0 (r936 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5, 8] 2) t
  exact u

private theorem r1056 : Row P [0, 0, 0, 0, 0, 0, 1, 5, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    240, 0, 192,
    72, 972⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 5, 9] 0 (r753 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 5, 9] 0) t
  exact u

private theorem r1057 : Row P [0, 0, 0, 0, 0, 0, 0, 5, 9] 1
    ⟨0, 0, 0,
    0, 36, 28,
    1491, 0, 1008,
    378, 5208⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 9] 1 (r741 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 8] 1 (r752 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 5, 9] 0 (r1056 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5, 9] 1) t
  exact u

private theorem r1058 : Row P [0, 0, 0, 0, 0, 0, 0, 5, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    35, 0, 22,
    7, 196⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 10] 0 (r742 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 9] 0 (r753 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1059 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 5] 9
    ⟨42749334306, 708804605880, 13548260127528,
    -4600313316396, 47691001706544, -27502171260900,
    24905729261, 1962131119956, -33986828269766,
    6949850783491, -1193258444⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 5] 9 (r755 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 0, 0, 5] 8 (r938 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 0, 0, 5] 7 (r1003 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 0, 0, 5] 6 (r1033 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 0, 0, 5] 5 (r1049 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 0, 0, 5] 4 (r1051 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 0, 0, 5] 3 (r1053 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 0, 0, 5] 2 (r1055 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 0, 0, 5] 1 (r1057 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 0, 0, 5] 0 (r1058 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 5] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1060 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 5] 10
    ⟨484374505608, 5779767567420, 113921419993800,
    -43240887098220, 358149335367225, -235158445284480,
    333223269344, 19584097325100, -266938785489079,
    61941010878032, -18319188146⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4] 10 (r744 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 0, 0, 5] 9 (r1059 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 0, 0, 5] 8 (r938 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 0, 0, 5] 7 (r1003 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 0, 0, 5] 6 (r1033 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 0, 0, 5] 5 (r1049 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 0, 0, 5] 4 (r1051 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 0, 0, 5] 3 (r1053 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 0, 0, 5] 2 (r1055 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 0, 0, 5] 1 (r1057 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 0, 0, 5] 0 (r1058 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 5] 10) t
  exact u

private theorem r1061 : Row P [0, 0, 0, 0, 0, 0, 1, 6, 6] 2
    ⟨0, 0, 420,
    280, 16384, 29970,
    82026, -260, 253038,
    190500, 0⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 6, 6] 2 (r757 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 6, 6] 1 (r940 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 6, 6] 0 (r1004 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 6, 6] 2) t
  exact u

private theorem r1062 : Row P [0, 0, 0, 0, 0, 0, 0, 6, 6] 3
    ⟨0, 70, 6650,
    3990, 136542, 229516,
    490140, -4060, 1359260,
    1031156, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 6] 3 (r748 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 6, 5] 3 (r748 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 6, 6] 2 (r1061 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 6, 6] 1 (r940 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 6, 6] 0 (r1004 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 6, 6] 3) t
  exact u

private theorem r1063 : Row P [0, 0, 0, 0, 0, 0, 1, 6, 7] 1
    ⟨0, 0, 0,
    0, 273, 455,
    4537, 0, 9945,
    6630, 3380⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 6, 7] 1 (r759 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 6, 7] 0 (r941 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 6, 7] 1) t
  exact u

private theorem r1064 : Row P [0, 0, 0, 0, 0, 0, 0, 6, 7] 2
    ⟨0, 0, 56,
    35, 2997, 4599,
    27017, -35, 52849,
    35350, 18340⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 7] 2 (r750 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 6, 6] 2 (r757 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 6, 7] 1 (r1063 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 6, 7] 0 (r941 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 6, 7] 2) t
  exact u

private theorem r1065 : Row P [0, 0, 0, 0, 0, 0, 1, 6, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    192, 0, 312,
    180, 372⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 6, 8] 0 (r760 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 6, 8] 0) t
  exact u

private theorem r1066 : Row P [0, 0, 0, 0, 0, 0, 0, 6, 8] 1
    ⟨0, 0, 0,
    0, 42, 56,
    1147, 0, 1638,
    945, 1988⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 8] 1 (r752 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 6, 7] 1 (r759 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 6, 8] 0 (r1065 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 6, 8] 1) t
  exact u

private theorem r1067 : Row P [0, 0, 0, 0, 0, 0, 0, 6, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    36, 0, 42,
    21, 112⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 9] 0 (r753 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 6, 8] 0 (r760 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 6, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1068 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 6] 8
    ⟨352864190, 12811694840, 356296321500,
    -73870563970, 3015292085988, -786694018236,
    6685576906240, 31440274740, -2214682500310,
    202015863791, -7505120⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 6] 8 (r762 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 0, 0, 6] 7 (r943 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 0, 0, 6] 6 (r1006 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 0, 0, 6] 5 (r1035 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 0, 0, 6] 4 (r1051 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 0, 0, 6] 3 (r1062 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 0, 0, 6] 2 (r1064 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 0, 0, 6] 1 (r1066 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 0, 0, 6] 0 (r1067 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 6] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1069 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 6] 9
    ⟨4414334148, 119184360120, 3084685755984,
    -750326729544, 23031295372350, -6973202190780,
    46352834710661, 336134566824, -17622990245972,
    1862977326784, -135934624⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5] 9 (r755 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 0, 0, 6] 8 (r1068 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 0, 0, 6] 7 (r943 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 0, 0, 6] 6 (r1006 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 0, 0, 6] 5 (r1035 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 0, 0, 6] 4 (r1051 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 0, 0, 6] 3 (r1062 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 0, 0, 6] 2 (r1064 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 0, 0, 6] 1 (r1066 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 0, 0, 6] 0 (r1067 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 6] 9) t
  exact u

private theorem r1070 : Row P [0, 0, 0, 0, 0, 0, 1, 7, 7] 0
    ⟨0, 0, 0,
    0, 0, 0,
    144, 0, 360,
    240, 120⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 7, 7] 0 (r763 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 7, 7] 0) t
  exact u

private theorem r1071 : Row P [0, 0, 0, 0, 0, 0, 0, 7, 7] 1
    ⟨0, 0, 0,
    0, 42, 70,
    842, 0, 1890,
    1260, 640⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 6, 7] 1 (r759 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 7, 6] 1 (r759 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 7, 7] 0 (r1070 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 7, 7] 1) t
  exact u

private theorem r1072 : Row P [0, 0, 0, 0, 0, 0, 0, 7, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    28, 0, 56,
    35, 41⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 6, 8] 0 (r760 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 7, 7] 0 (r763 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 7, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1073 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 7] 7
    ⟨2084187, 145793270, 6157867660,
    -810481665, 95421057606, -14434842954,
    501289343758, 350378280, -72884267386,
    3821339375, 505345407953⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 7] 7 (r765 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 0, 7] 6 (r945 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 0, 7] 5 (r1008 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 0, 7] 4 (r1037 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 0, 7] 3 (r1053 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 0, 7] 2 (r1064 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 0, 7] 1 (r1071 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 0, 7] 0 (r1072 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 7] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1074 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 7] 8
    ⟨30355360, 1524293316, 55965043904,
    -9077738488, 745899967680, -134749045536,
    3484374078360, 4113485880, -592965121770,
    37054428264, 3201012916715⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6] 8 (r762 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 0, 7] 7 (r1073 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 0, 7] 6 (r945 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 0, 7] 5 (r1008 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 0, 7] 4 (r1037 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 0, 7] 3 (r1053 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 0, 7] 2 (r1064 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 0, 7] 1 (r1071 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 0, 7] 0 (r1072 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 7] 8) t
  exact u

private theorem r1075 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 8] 6
    ⟨8223, 1136465, 76153180,
    -6271560, 1994437473, -187720106,
    19160576414, 2773785, -1585992156,
    51536415, 46025941219⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 8] 6 (r767 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 0, 8] 5 (r947 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 0, 8] 4 (r1010 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 0, 8] 3 (r1039 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 0, 8] 2 (r1055 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 0, 8] 1 (r1066 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 0, 8] 0 (r1072 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 8] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1076 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 8] 7
    ⟨154469, 13839210, 745464713,
    -81047869, 16141146819, -1890824775,
    134078881160, 37481724, -13352962112,
    538568065, 287573487031⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 7] 7 (r765 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 0, 8] 6 (r1075 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 0, 8] 5 (r947 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 0, 8] 4 (r1010 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 0, 8] 3 (r1039 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 0, 8] 2 (r1055 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 0, 8] 1 (r1066 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 0, 8] 0 (r1072 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 8] 7) t
  exact u

private theorem r1077 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 9] 5
    ⟨17, 5860, 686710,
    -32535, 30365580, -1771280,
    494051998, 14770, -25133514,
    505673, 2181790296⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 9] 5 (r769 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 0, 9] 4 (r949 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 0, 9] 3 (r1012 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 0, 9] 2 (r1041 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 0, 9] 1 (r1057 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 0, 9] 0 (r1067 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 9] 5) t
  exact u

private theorem r1078 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 9] 6
    ⟨538, 91065, 7564520,
    -533580, 259444773, -20098596,
    3504394132, 252875, -223327756,
    5947260, 13435916719⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 8] 6 (r767 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 0, 9] 5 (r1077 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 0, 9] 4 (r949 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 0, 9] 3 (r1012 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 0, 9] 2 (r1041 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 0, 9] 1 (r1057 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 0, 9] 0 (r1067 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 9] 6) t
  exact u

private theorem r1079 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 10] 4
    ⟨0, 16, 4298,
    -90, 346416, -11564,
    9546005, 42, -298234,
    3437, 71760892⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 10] 4 (r771 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 0, 10] 3 (r951 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 0, 10] 2 (r1014 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 0, 10] 1 (r1043 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 0, 10] 0 (r1058 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 10] 4) t
  exact u

private theorem r1080 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 10] 5
    ⟨1, 410, 58250,
    -2425, 3238335, -161550,
    69461491, 1180, -2898596,
    49728, 435230628⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 9] 5 (r769 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 0, 10] 4 (r1079 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 0, 10] 3 (r951 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 0, 10] 2 (r1014 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 0, 10] 1 (r1043 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 0, 10] 0 (r1058 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 10] 5) t
  exact u

private theorem r1081 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 11] 3
    ⟨0, 0, 15,
    0, 2856, -42,
    143955, 0, -2555,
    13, 1841910⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 11] 3 (r773 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 0, 11] 2 (r953 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 0, 11] 1 (r1016 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 0, 11] 0 (r1044 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 11] 3) t
  exact u

private theorem r1082 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 11] 4
    ⟨0, 1, 320,
    -6, 31528, -924,
    1099616, 3, -29317,
    296, 10994074⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 10] 4 (r771 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 0, 11] 3 (r1081 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 0, 11] 2 (r953 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 0, 11] 1 (r1016 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 0, 11] 0 (r1044 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 11] 4) t
  exact u

private theorem r1083 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 12] 2
    ⟨0, 0, 0,
    0, 14, 0,
    1673, 0, -13,
    0, 39340⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 12] 2 (r775 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 0, 12] 1 (r955 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 0, 12] 0 (r1017 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 12] 2) t
  exact u

private theorem r1084 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 12] 3
    ⟨0, 0, 1,
    0, 228, -3,
    14140, 0, -220,
    1, 230930⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 11] 3 (r773 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 0, 12] 2 (r1083 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 0, 12] 1 (r955 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 0, 12] 0 (r1017 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 12] 3) t
  exact u

private theorem r1085 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 13] 1
    ⟨0, 0, 0,
    0, 0, 0,
    13, 0, 0,
    0, 728⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 13] 1 (r777 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 0, 13] 0 (r956 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 13] 1) t
  exact u

private theorem r1086 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 13] 2
    ⟨0, 0, 0,
    0, 1, 0,
    144, 0, -1,
    0, 4200⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 12] 2 (r775 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 0, 13] 1 (r1085 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 0, 13] 0 (r956 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 13] 2) t
  exact u

private theorem r1087 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 14] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 12⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 14] 0 (r778 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 14] 0) t
  exact u

private theorem r1088 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 14] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 68⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 13] 1 (r777 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 0, 14] 0 (r1087 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 14] 1) t
  exact u

private theorem r1089 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 15] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 14] 0 (r778 P)
    (done_row P))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 15] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1090 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1] 14
    ⟨1659753606999874386, -18134591957800969651, 16379101860239107808,
    38959822298991441848, -7939741174132920243, -34423904658118567956,
    1966293305829753460, -9120213879460889205, 5414553910002207334,
    3694184724519161964, -193712247047417979⟩ := by
  have t := (prepend_row 12 [0, 0, 0, 0, 0, 0, 0, 0] 14 (r780 P)
    (prepend_row 14 [2, 0, 0, 0, 0, 0, 0, 0, 0] 13 (r958 P)
    (prepend_row (-91) [3, 0, 0, 0, 0, 0, 0, 0, 0] 12 (r1019 P)
    (prepend_row 364 [4, 0, 0, 0, 0, 0, 0, 0, 0] 11 (r1046 P)
    (prepend_row (-1001) [5, 0, 0, 0, 0, 0, 0, 0, 0] 10 (r1060 P)
    (prepend_row 2002 [6, 0, 0, 0, 0, 0, 0, 0, 0] 9 (r1069 P)
    (prepend_row (-3003) [7, 0, 0, 0, 0, 0, 0, 0, 0] 8 (r1074 P)
    (prepend_row 3432 [8, 0, 0, 0, 0, 0, 0, 0, 0] 7 (r1076 P)
    (prepend_row (-3003) [9, 0, 0, 0, 0, 0, 0, 0, 0] 6 (r1078 P)
    (prepend_row 2002 [10, 0, 0, 0, 0, 0, 0, 0, 0] 5 (r1080 P)
    (prepend_row (-1001) [11, 0, 0, 0, 0, 0, 0, 0, 0] 4 (r1082 P)
    (prepend_row 364 [12, 0, 0, 0, 0, 0, 0, 0, 0] 3 (r1084 P)
    (prepend_row (-91) [13, 0, 0, 0, 0, 0, 0, 0, 0] 2 (r1086 P)
    (prepend_row 14 [14, 0, 0, 0, 0, 0, 0, 0, 0] 1 (r1088 P)
    (prepend_row (-1) [15, 0, 0, 0, 0, 0, 0, 0, 0] 0 (r1089 P)
    (done_row P))))))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0] 14) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r1091 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0] 15
    ⟨17107585721375470321, -191931982324078279920, 177198474955513336325,
    424589285931070957515, -87792583241304865455, -384645109109071070715,
    22257182150006216244, -102694968077544523590, 62060192615156129016,
    42462673042242087817, -2251016904948801601⟩ := by
  have t := (prepend_row 15 [1, 0, 0, 0, 0, 0, 0, 0, 0] 14 (r1090 P)
    (prepend_row (-105) [2, 0, 0, 0, 0, 0, 0, 0, 0] 13 (r958 P)
    (prepend_row 455 [3, 0, 0, 0, 0, 0, 0, 0, 0] 12 (r1019 P)
    (prepend_row (-1365) [4, 0, 0, 0, 0, 0, 0, 0, 0] 11 (r1046 P)
    (prepend_row 3003 [5, 0, 0, 0, 0, 0, 0, 0, 0] 10 (r1060 P)
    (prepend_row (-5005) [6, 0, 0, 0, 0, 0, 0, 0, 0] 9 (r1069 P)
    (prepend_row 6435 [7, 0, 0, 0, 0, 0, 0, 0, 0] 8 (r1074 P)
    (prepend_row (-6435) [8, 0, 0, 0, 0, 0, 0, 0, 0] 7 (r1076 P)
    (prepend_row 5005 [9, 0, 0, 0, 0, 0, 0, 0, 0] 6 (r1078 P)
    (prepend_row (-3003) [10, 0, 0, 0, 0, 0, 0, 0, 0] 5 (r1080 P)
    (prepend_row 1365 [11, 0, 0, 0, 0, 0, 0, 0, 0] 4 (r1082 P)
    (prepend_row (-455) [12, 0, 0, 0, 0, 0, 0, 0, 0] 3 (r1084 P)
    (prepend_row 105 [13, 0, 0, 0, 0, 0, 0, 0, 0] 2 (r1086 P)
    (prepend_row (-15) [14, 0, 0, 0, 0, 0, 0, 0, 0] 1 (r1088 P)
    (prepend_row 1 [15, 0, 0, 0, 0, 0, 0, 0, 0] 0 (r1089 P)
    (done_row P))))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0] 15) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1092 : Row P [0, 0, 2, 2, 2, 2, 2, 2, 2, 2] 0
    ⟨6720, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 1, 2, 2, 2, 2, 2, 2, 2] 0 (r781 P)
    (prepend_row 1 [0, 2, 1, 2, 2, 2, 2, 2, 2] 0 (r781 P)
    (prepend_row 1 [0, 2, 2, 1, 2, 2, 2, 2, 2] 0 (r781 P)
    (prepend_row 1 [0, 2, 2, 2, 1, 2, 2, 2, 2] 0 (r781 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 1, 2, 2, 2] 0 (r781 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 1, 2, 2] 0 (r781 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 2, 1, 2] 0 (r781 P)
    (prepend_row 1 [0, 2, 2, 2, 2, 2, 2, 2, 1] 0 (r781 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 2, 2, 2, 2, 2, 2, 2, 2] 0) t
  exact u

private theorem r1093 : Row P [0, 0, 1, 2, 2, 2, 2, 2, 2, 2] 1
    ⟨94080, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 2, 2, 2, 2, 2, 2, 2] 1 (r782 P)
    (prepend_row 1 [2, 0, 0, 2, 2, 2, 2, 2, 2, 2] 0 (r1092 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 2, 2, 2] 1) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1094 : Row P [0, 0, 0, 2, 2, 2, 2, 2, 2, 2] 2
    ⟨827624, -270270, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2, 2, 2] 2 (r784 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2, 2, 2] 2 (r784 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2, 2, 2] 2 (r784 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2, 2, 2] 2 (r784 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1, 2, 2] 2 (r784 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 1, 2] 2 (r784 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 2, 1] 2 (r784 P)
    (prepend_row 2 [1, 0, 0, 2, 2, 2, 2, 2, 2, 2] 1 (r1093 P)
    (prepend_row (-1) [2, 0, 0, 2, 2, 2, 2, 2, 2, 2] 0 (r1092 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2, 2, 2] 2) t
  exact u

private theorem r1095 : Row P [0, 0, 1, 2, 2, 2, 2, 2, 2, 3] 0
    ⟨1768, 38610, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 2, 2, 2, 2, 2, 2, 3] 0 (r783 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 2, 2, 2, 2, 2, 2, 3] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1096 : Row P [0, 0, 0, 2, 2, 2, 2, 2, 2, 3] 1
    ⟨19096, 270270, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2, 2, 3] 1 (r786 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2, 2, 3] 1 (r786 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2, 2, 3] 1 (r786 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2, 2, 3] 1 (r786 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1, 2, 3] 1 (r786 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 1, 3] 1 (r786 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 2, 2] 1 (r782 P)
    (prepend_row 1 [1, 0, 0, 2, 2, 2, 2, 2, 2, 3] 0 (r1095 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2, 2, 3] 1) t
  exact u

private theorem r1097 : Row P [0, 0, 0, 2, 2, 2, 2, 2, 2, 4] 0
    ⟨208, 9810, 115200,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2, 2, 4] 0 (r788 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2, 2, 4] 0 (r788 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2, 2, 4] 0 (r788 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2, 2, 4] 0 (r788 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1, 2, 4] 0 (r788 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 1, 4] 0 (r788 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 2, 3] 0 (r783 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2, 2, 4] 0) t
  exact u

private theorem r1098 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 2, 2] 3
    ⟨12691112, -12024810, 1612800,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 2, 2, 2, 2, 2, 2] 3 (r785 P)
    (prepend_row 3 [2, 0, 0, 0, 2, 2, 2, 2, 2, 2] 2 (r1094 P)
    (prepend_row (-3) [3, 0, 0, 0, 2, 2, 2, 2, 2, 2] 1 (r1096 P)
    (prepend_row 1 [4, 0, 0, 0, 2, 2, 2, 2, 2, 2] 0 (r1097 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 2, 2] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1099 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 2, 2] 4
    ⟨117016754, -184000410, 44626680,
    14515200, -3243240, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 2, 2] 4 (r791 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 2, 2] 4 (r791 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 2, 2] 4 (r791 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 2, 2] 4 (r791 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 1, 2] 4 (r791 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2, 1] 4 (r791 P)
    (prepend_row 4 [1, 0, 0, 0, 2, 2, 2, 2, 2, 2] 3 (r1098 P)
    (prepend_row (-6) [2, 0, 0, 0, 2, 2, 2, 2, 2, 2] 2 (r1094 P)
    (prepend_row 4 [3, 0, 0, 0, 2, 2, 2, 2, 2, 2] 1 (r1096 P)
    (prepend_row (-1) [4, 0, 0, 0, 2, 2, 2, 2, 2, 2] 0 (r1097 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 2, 2] 4) t
  exact u

private theorem r1100 : Row P [0, 0, 0, 2, 2, 2, 2, 2, 3, 3] 0
    ⟨392, 16140, 0,
    57600, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 1, 2, 2, 2, 2, 3, 3] 0 (r793 P)
    (prepend_row 1 [0, 0, 2, 1, 2, 2, 2, 3, 3] 0 (r793 P)
    (prepend_row 1 [0, 0, 2, 2, 1, 2, 2, 3, 3] 0 (r793 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 1, 2, 3, 3] 0 (r793 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 1, 3, 3] 0 (r793 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 2, 3] 0 (r783 P)
    (prepend_row 1 [0, 0, 2, 2, 2, 2, 2, 3, 2] 0 (r783 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 2, 2, 2, 2, 2, 3, 3] 0) t
  exact u

private theorem r1101 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 2, 3] 2
    ⟨280952, 3828090, 0,
    -806400, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 2, 2, 2, 2, 2, 3] 2 (r787 P)
    (prepend_row 2 [2, 0, 0, 0, 2, 2, 2, 2, 2, 3] 1 (r1096 P)
    (prepend_row (-1) [3, 0, 0, 0, 2, 2, 2, 2, 2, 3] 0 (r1100 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 2, 3] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1102 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 2, 3] 3
    ⟨2925675, 26795255, 387940,
    -14249340, 0, 1081080,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 2, 3] 3 (r796 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 2, 3] 3 (r796 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 2, 3] 3 (r796 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 2, 3] 3 (r796 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 1, 3] 3 (r796 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2, 2] 3 (r785 P)
    (prepend_row 3 [1, 0, 0, 0, 2, 2, 2, 2, 2, 3] 2 (r1101 P)
    (prepend_row (-3) [2, 0, 0, 0, 2, 2, 2, 2, 2, 3] 1 (r1096 P)
    (prepend_row 1 [3, 0, 0, 0, 2, 2, 2, 2, 2, 3] 0 (r1100 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 2, 3] 3) t
  exact u

private theorem r1103 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 2, 4] 1
    ⟨2912, 137340, 1612800,
    0, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 2, 2, 2, 2, 2, 4] 1 (r789 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 2, 2, 2, 4] 0 (r1097 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 2, 4] 1) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1104 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 2, 4] 2
    ⟨38685, 1179895, 10901660,
    -265860, 0, -1081080,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 2, 4] 2 (r798 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 2, 4] 2 (r798 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 2, 4] 2 (r798 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 2, 4] 2 (r798 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 1, 4] 2 (r798 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2, 3] 2 (r787 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 2, 2, 2, 4] 1 (r1103 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 2, 2, 2, 4] 0 (r1097 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 2, 4] 2) t
  exact u

private theorem r1105 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 2, 5] 0
    ⟨13, 1950, 69420,
    0, 540540, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 2, 2, 2, 2, 2, 5] 0 (r790 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 2, 5] 0) t
  exact u

private theorem r1106 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 2, 5] 1
    ⟨286, 21510, 531720,
    0, 3243240, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 2, 5] 1 (r800 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 2, 5] 1 (r800 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 2, 5] 1 (r800 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 2, 5] 1 (r800 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 1, 5] 1 (r800 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2, 4] 1 (r789 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 2, 2, 2, 5] 0 (r1105 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 2, 5] 1) t
  exact u

private theorem r1107 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 2, 6] 0
    ⟨1, 210, 11820,
    0, 194940, 0,
    691200, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 2, 6] 0 (r802 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 2, 6] 0 (r802 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 2, 6] 0 (r802 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 2, 6] 0 (r802 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 1, 6] 0 (r802 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2, 5] 0 (r790 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 2, 6] 0) t
  exact u

private theorem r1108 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 2, 2] 5
    ⟨1928297714, -4870705560, 1708431480,
    1121337000, -240513840, -162162000,
    9676800, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 2, 2] 5 (r792 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 2, 2, 2, 2, 2] 4 (r1099 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 2, 2, 2, 2, 2] 3 (r1102 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 2, 2, 2, 2, 2] 2 (r1104 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 2, 2, 2, 2, 2] 1 (r1106 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 2, 2, 2, 2, 2] 0 (r1107 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 2, 2] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1109 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 2, 2] 6
    ⟨18377617484, -58851246950, 25184293400,
    21862417500, -4804606800, -5608953000,
    344093400, -243243000, 145152000,
    96768000, -5405400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 2, 2] 6 (r805 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 2, 2] 6 (r805 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 2, 2] 6 (r805 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 1, 2] 6 (r805 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 1] 6 (r805 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 2, 2, 2, 2, 2] 5 (r1108 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 2, 2, 2, 2, 2] 4 (r1099 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 2, 2, 2, 2, 2] 3 (r1102 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 2, 2, 2, 2, 2] 2 (r1104 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 2, 2, 2, 2, 2] 1 (r1106 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 2, 2, 2, 2, 2] 0 (r1107 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 2, 2] 6) t
  exact u

private theorem r1110 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 3, 3] 1
    ⟨5488, 225960, 0,
    806400, 0, 0,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 2, 2, 2, 2, 3, 3] 1 (r794 P)
    (prepend_row 1 [2, 0, 0, 0, 2, 2, 2, 2, 3, 3] 0 (r1100 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 3, 3] 1) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1111 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 3, 3] 2
    ⟨69632, 1811064, 0,
    4299624, 0, 0,
    0, -216216, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 3, 3] 2 (r808 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 3, 3] 2 (r808 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 3, 3] 2 (r808 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 3, 3] 2 (r808 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2, 3] 2 (r787 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 3, 2] 2 (r787 P)
    (prepend_row 2 [1, 0, 0, 0, 2, 2, 2, 2, 3, 3] 1 (r1110 P)
    (prepend_row (-1) [2, 0, 0, 0, 2, 2, 2, 2, 3, 3] 0 (r1100 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 3, 3] 2) t
  exact u

private theorem r1112 : Row P [0, 0, 0, 1, 2, 2, 2, 2, 3, 4] 0
    ⟨39, 5161, 54548,
    41652, 0, 216216,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 2, 2, 2, 2, 3, 4] 0 (r795 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 2, 3, 4] 0) t
  exact u

private theorem r1113 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 3, 4] 1
    ⟨795, 51755, 387940,
    265860, 0, 1081080,
    0, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 3, 4] 1 (r810 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 3, 4] 1 (r810 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 3, 4] 1 (r810 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 3, 4] 1 (r810 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2, 4] 1 (r789 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 3, 3] 1 (r794 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 2, 2, 3, 4] 0 (r1112 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 3, 4] 1) t
  exact u

private theorem r1114 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 3, 5] 0
    ⟨4, 739, 18512,
    7092, 131148, 77976,
    0, 0, 138240,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 3, 5] 0 (r812 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 3, 5] 0 (r812 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 3, 5] 0 (r812 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 3, 5] 0 (r812 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 2, 5] 0 (r790 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 3, 4] 0 (r795 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 3, 5] 0) t
  exact u

private theorem r1115 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 2, 3] 4
    ⟨46637164, 376236574, 23017232,
    -424389168, -1836072, 63773136,
    0, 9729720, -1935360,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 2, 3] 4 (r797 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 2, 2, 2, 2, 3] 3 (r1102 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 2, 2, 2, 2, 3] 2 (r1111 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 2, 2, 2, 2, 3] 1 (r1113 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 2, 2, 2, 2, 3] 0 (r1114 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 2, 3] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1116 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 2, 3] 5
    ⟨479858320, 2445141934, 435371720,
    -4336144680, -61359480, 867270600,
    2371320, 230164200, -47529720,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 2, 3] 5 (r815 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 2, 3] 5 (r815 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 2, 3] 5 (r815 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 1, 3] 5 (r815 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 2] 5 (r792 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 2, 2, 2, 2, 3] 4 (r1115 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 2, 2, 2, 2, 3] 3 (r1102 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 2, 2, 2, 2, 3] 2 (r1111 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 2, 2, 2, 2, 3] 1 (r1113 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 2, 2, 2, 2, 3] 0 (r1114 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 2, 3] 5) t
  exact u

private theorem r1117 : Row P [0, 0, 0, 0, 2, 2, 2, 2, 4, 4] 0
    ⟨6, 1082, 16936,
    14184, 0, 155952,
    0, 0, 0,
    138240, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 2, 4, 4] 0 (r817 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 2, 4, 4] 0 (r817 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 2, 4, 4] 0 (r817 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 1, 4, 4] 0 (r817 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 3, 4] 0 (r795 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 4, 3] 0 (r795 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 2, 4, 4] 0) t
  exact u

private theorem r1118 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 2, 4] 3
    ⟨595989, 17392573, 163413404,
    -11765124, 0, -46465272,
    0, 0, 0,
    1935360, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 2, 4] 3 (r799 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 2, 2, 2, 4] 2 (r1104 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 2, 2, 2, 4] 1 (r1113 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 2, 2, 2, 4] 0 (r1117 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 2, 4] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1119 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 2, 4] 4
    ⟨7118060, 144974009, 1180320988,
    -159081300, -322560, -510179040,
    0, 3923640, -854280,
    37852920, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 2, 4] 4 (r820 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 2, 4] 4 (r820 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 2, 4] 4 (r820 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 1, 4] 4 (r820 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 3] 4 (r797 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 2, 2, 2, 4] 3 (r1118 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 2, 2, 2, 4] 2 (r1104 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 2, 2, 2, 4] 1 (r1113 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 2, 2, 2, 4] 0 (r1117 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 2, 4] 4) t
  exact u

private theorem r1120 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 2, 5] 2
    ⟨4234, 312304, 7716632,
    -99288, 46812528, -1091664,
    0, 0, -1935360,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 2, 5] 2 (r801 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 2, 2, 2, 5] 1 (r1106 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 2, 2, 2, 5] 0 (r1114 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 2, 5] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1121 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 2, 5] 3
    ⟨65437, 3117556, 60534992,
    -2247840, 303591960, -18937800,
    0, 0, -28176120,
    854280, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 2, 5] 3 (r822 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 2, 5] 3 (r822 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 2, 5] 3 (r822 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 1, 5] 3 (r822 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 4] 3 (r799 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 2, 2, 2, 5] 2 (r1120 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 2, 2, 2, 5] 1 (r1106 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 2, 2, 2, 5] 0 (r1114 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 2, 5] 3) t
  exact u

private theorem r1122 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 2, 6] 1
    ⟨14, 2940, 165480,
    0, 2729160, 0,
    9676800, 0, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 2, 6] 1 (r803 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 2, 2, 2, 6] 0 (r1107 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 2, 6] 1) t
  exact u

private theorem r1123 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 2, 6] 2
    ⟨365, 37941, 1473780,
    -13020, 18859680, -226800,
    55689480, 0, -854280,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 2, 6] 2 (r824 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 2, 6] 2 (r824 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 2, 6] 2 (r824 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 1, 6] 2 (r824 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 5] 2 (r801 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 2, 2, 2, 6] 1 (r1122 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 2, 2, 2, 6] 0 (r1107 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 2, 6] 2) t
  exact u

private theorem r1124 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 2, 7] 0
    ⟨0, 13, 1976,
    0, 74412, 0,
    716040, 0, 0,
    0, 1081080⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 2, 7] 0 (r804 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 2, 7] 0) t
  exact u

private theorem r1125 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 2, 7] 1
    ⟨1, 275, 21700,
    0, 567000, 0,
    4271400, 0, 0,
    0, 5405400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 2, 7] 1 (r826 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 2, 7] 1 (r826 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 2, 7] 1 (r826 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 1, 7] 1 (r826 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 6] 1 (r803 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 2, 2, 7] 0 (r1124 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 2, 7] 1) t
  exact u

private theorem r1126 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 2, 8] 0
    ⟨0, 1, 200,
    0, 10620, 0,
    163080, 0, 0,
    0, 528120⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 2, 8] 0 (r828 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 2, 8] 0 (r828 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 2, 8] 0 (r828 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 1, 8] 0 (r828 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 7] 0 (r804 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 2, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1127 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2, 2] 7
    ⟨321664304640, -1386661475521, 714516567100,
    830598274800, -175625719920, -309842366400,
    18315249120, -26748678600, 15539428800,
    10389519000, -560173320⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 2, 2] 7 (r806 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 2, 2, 2, 2] 6 (r1109 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 2, 2, 2, 2] 5 (r1116 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 2, 2, 2, 2] 4 (r1119 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 2, 2, 2, 2] 3 (r1121 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 2, 2, 2, 2] 2 (r1123 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 2, 2, 2, 2] 1 (r1125 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 2, 2, 2, 2] 0 (r1126 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2, 2] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1128 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 2] 8
    ⟨3153133824828, -15551954669131, 8884204810908,
    11535002758440, -2494147131000, -5172423943680,
    313109516160, -574189938000, 344166807600,
    230777240400, -12771987480⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 2] 8 (r831 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 2] 8 (r831 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 2] 8 (r831 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 1] 8 (r831 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 2, 2, 2, 2] 7 (r1127 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 2, 2, 2, 2] 6 (r1109 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 2, 2, 2, 2] 5 (r1116 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 2, 2, 2, 2] 4 (r1119 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 2, 2, 2, 2] 3 (r1121 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 2, 2, 2, 2] 2 (r1123 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 2, 2, 2, 2] 1 (r1125 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 2, 2, 2, 2] 0 (r1126 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 2] 8) t
  exact u

private theorem r1129 : Row P [0, 0, 0, 1, 2, 2, 2, 3, 3, 3] 0
    ⟨78, 9204, 0,
    91494, 0, 0,
    0, 54054, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 2, 2, 2, 3, 3, 3] 0 (r807 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 2, 2, 2, 3, 3, 3] 0) t
  exact u

private theorem r1130 : Row P [0, 0, 0, 0, 2, 2, 2, 3, 3, 3] 1
    ⟨1488, 85236, 0,
    538776, 0, 0,
    0, 216216, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 3, 3, 3] 1 (r833 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 3, 3, 3] 1 (r833 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 3, 3, 3] 1 (r833 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 3, 3] 1 (r794 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 2, 3] 1 (r794 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 3, 2] 1 (r794 P)
    (prepend_row 1 [1, 0, 0, 0, 2, 2, 2, 3, 3, 3] 0 (r1129 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 3, 3, 3] 1) t
  exact u

private theorem r1131 : Row P [0, 0, 0, 0, 2, 2, 2, 3, 3, 4] 0
    ⟨12, 1934, 14080,
    25254, 0, 92160,
    0, 19494, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 2, 3, 3, 4] 0 (r835 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 2, 3, 3, 4] 0 (r835 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 1, 3, 3, 4] 0 (r835 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 2, 3, 4] 0 (r795 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 2, 4] 0 (r795 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 3, 3] 0 (r807 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 2, 3, 3, 4] 0) t
  exact u

private theorem r1132 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 3, 3] 3
    ⟨1071128, 26532256, 197120,
    53523036, 0, 1290240,
    0, -9456804, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 3, 3] 3 (r809 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 2, 2, 2, 3, 3] 2 (r1111 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 2, 2, 2, 3, 3] 1 (r1130 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 2, 2, 2, 3, 3] 0 (r1131 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 3, 3] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1133 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 3, 3] 4
    ⟨12328020, 207397048, 6180440,
    234134166, -486780, 28760760,
    0, -85061340, -758520,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 3, 3] 4 (r838 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 3, 3] 4 (r838 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 3, 3] 4 (r838 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 3] 4 (r797 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 2] 4 (r797 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 2, 2, 2, 3, 3] 3 (r1132 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 2, 2, 2, 3, 3] 2 (r1111 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 2, 2, 2, 3, 3] 1 (r1130 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 2, 2, 2, 3, 3] 0 (r1131 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 3, 3] 4) t
  exact u

private theorem r1134 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 3, 4] 2
    ⟨11757, 749249, 5621980,
    3634344, 0, 14925960,
    0, -272916, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 3, 4] 2 (r811 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 2, 2, 3, 4] 1 (r1113 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 2, 2, 3, 4] 0 (r1131 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 3, 4] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1135 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 3, 4] 3
    ⟨170930, 6900870, 41580630,
    21418530, 0, 76068720,
    0, -3810240, 0,
    379260, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 3, 4] 3 (r841 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 3, 4] 3 (r841 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 3, 4] 3 (r841 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 4] 3 (r799 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 3] 3 (r809 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 2, 2, 3, 4] 2 (r1134 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 2, 2, 3, 4] 1 (r1113 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 2, 2, 3, 4] 0 (r1131 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 3, 4] 3) t
  exact u

private theorem r1136 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 3, 5] 1
    ⟨56, 10346, 259168,
    99288, 1836072, 1091664,
    0, 0, 1935360,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 3, 5] 1 (r813 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 2, 2, 3, 5] 0 (r1114 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 3, 5] 1) t
  exact u

private theorem r1137 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 3, 5] 2
    ⟨1341, 120803, 2138500,
    697746, 11936820, 6007680,
    0, -56700, 8918280,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 3, 5] 2 (r843 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 3, 5] 2 (r843 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 3, 5] 2 (r843 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 5] 2 (r801 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 4] 2 (r811 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 2, 2, 3, 5] 1 (r1136 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 2, 2, 3, 5] 0 (r1114 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 3, 5] 2) t
  exact u

private theorem r1138 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 3, 6] 0
    ⟨0, 65, 5122,
    1482, 108108, 37206,
    420030, 0, 179010,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 3, 6] 0 (r814 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 3, 6] 0) t
  exact u

private theorem r1139 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 3, 6] 1
    ⟨5, 1209, 50820,
    13020, 758520, 226800,
    2371320, 0, 854280,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 3, 6] 1 (r845 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 3, 6] 1 (r845 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 3, 6] 1 (r845 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 6] 1 (r803 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 5] 1 (r813 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 2, 3, 6] 0 (r1138 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 3, 6] 1) t
  exact u

private theorem r1140 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 3, 7] 0
    ⟨0, 6, 690,
    150, 23040, 5310,
    189630, 0, 40770,
    0, 230400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 3, 7] 0 (r847 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 3, 7] 0 (r847 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 3, 7] 0 (r847 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 2, 7] 0 (r804 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 6] 0 (r814 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 3, 7] 0) t
  exact u

private theorem r1141 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2, 3] 6
    ⟨8156511890, 30883632726, 13708238040,
    -98004953550, -2804194260, 24732503460,
    210763980, 10614712500, -2075450580,
    56889000, -3225600⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 2, 3] 6 (r816 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 2, 2, 2, 3] 5 (r1116 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 2, 2, 2, 3] 4 (r1133 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 2, 2, 2, 3] 3 (r1135 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 2, 2, 2, 3] 2 (r1137 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 2, 2, 2, 3] 1 (r1139 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 2, 2, 2, 3] 0 (r1140 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2, 3] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1142 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 3] 7
    ⟨83978971034, 141930858062, 188584070605,
    -855904658301, -46255729170, 231234733800,
    4642628760, 128262495060, -24417677340,
    2174130000, -126446040⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 3] 7 (r850 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 3] 7 (r850 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 3] 7 (r850 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 2] 7 (r806 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 2, 2, 2, 3] 6 (r1141 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 2, 2, 2, 3] 5 (r1116 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 2, 2, 2, 3] 4 (r1133 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 2, 2, 2, 3] 3 (r1135 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 2, 2, 2, 3] 2 (r1137 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 2, 2, 2, 3] 1 (r1139 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 2, 2, 2, 3] 0 (r1140 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 3] 7) t
  exact u

private theorem r1143 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 4, 4] 1
    ⟨84, 15148, 237104,
    198576, 0, 2183328,
    0, 0, 0,
    1935360, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 4, 4] 1 (r818 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 2, 2, 4, 4] 0 (r1117 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 4, 4] 1) t
  exact u

private theorem r1144 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 4, 4] 2
    ⟨1980, 173130, 1891890,
    1417710, 0, 12337920,
    0, -113400, 0,
    9297540, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 4, 4] 2 (r852 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 4, 4] 2 (r852 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 4, 4] 2 (r852 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 4] 2 (r811 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 4, 3] 2 (r811 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 2, 2, 4, 4] 1 (r1143 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 2, 2, 4, 4] 0 (r1117 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 4, 4] 2) t
  exact u

private theorem r1145 : Row P [0, 0, 0, 0, 1, 2, 2, 2, 4, 5] 0
    ⟨0, 130, 6461,
    4446, 47853, 111618,
    0, 0, 179010,
    179010, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 2, 4, 5] 0 (r819 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 2, 4, 5] 0) t
  exact u

private theorem r1146 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 4, 5] 1
    ⟨10, 2341, 61292,
    39060, 322560, 680400,
    0, 0, 854280,
    854280, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 4, 5] 1 (r854 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 4, 5] 1 (r854 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 4, 5] 1 (r854 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 5] 1 (r813 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 4, 4] 1 (r818 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 2, 4, 5] 0 (r1145 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 4, 5] 1) t
  exact u

private theorem r1147 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 4, 6] 0
    ⟨0, 15, 1143,
    600, 20385, 21240,
    74430, 0, 81540,
    40770, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 4, 6] 0 (r856 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 4, 6] 0 (r856 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 4, 6] 0 (r856 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 6] 0 (r814 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 4, 5] 0 (r819 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 4, 6] 0) t
  exact u

private theorem r1148 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2, 4] 5
    ⟨117701090, 2196780435, 18830787402,
    -4068871800, -23906610, -12852231840,
    1042020, 296881200, -62929440,
    1427898780, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 2, 4] 5 (r821 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 2, 2, 2, 4] 4 (r1119 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 2, 2, 2, 4] 3 (r1135 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 2, 2, 2, 4] 2 (r1144 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 2, 2, 2, 4] 1 (r1146 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 2, 2, 2, 4] 0 (r1147 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2, 4] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1149 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 4] 6
    ⟨1335646055, 17714184714, 144567705918,
    -42519580425, -515203920, -115459815240,
    38717280, 4678827300, -1014895980,
    15612740640, -522900⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 4] 6 (r859 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 4] 6 (r859 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 4] 6 (r859 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 3] 6 (r816 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 2, 2, 2, 4] 5 (r1148 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 2, 2, 2, 4] 4 (r1119 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 2, 2, 2, 4] 3 (r1135 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 2, 2, 2, 4] 2 (r1144 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 2, 2, 2, 4] 1 (r1146 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 2, 2, 2, 4] 0 (r1147 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 4] 6) t
  exact u

private theorem r1150 : Row P [0, 0, 0, 0, 0, 2, 2, 2, 5, 5] 0
    ⟨0, 20, 1282,
    900, 12762, 31860,
    0, 0, 81540,
    81540, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 2, 5, 5] 0 (r861 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 2, 5, 5] 0 (r861 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 1, 5, 5] 0 (r861 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 4, 5] 0 (r819 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 5, 4] 0 (r819 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 2, 5, 5] 0) t
  exact u

private theorem r1151 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2, 5] 4
    ⟨1052514, 47662700, 935479972,
    -67944870, 4637597832, -563477040,
    0, 2551500, -844724160,
    50115240, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 2, 5] 4 (r823 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 2, 2, 2, 5] 3 (r1121 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 2, 2, 2, 5] 2 (r1137 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 2, 2, 2, 5] 1 (r1146 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 2, 2, 2, 5] 0 (r1150 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2, 5] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1152 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 5] 5
    ⟨13977470, 448590495, 7556301690,
    -852899670, 32137787514, -5812087680,
    150948, 66717000, -7646241960,
    678923280, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 5] 5 (r864 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 5] 5 (r864 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 5] 5 (r864 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 4] 5 (r821 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 2, 2, 2, 5] 4 (r1151 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 2, 2, 2, 5] 3 (r1121 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 2, 2, 2, 5] 2 (r1137 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 2, 2, 2, 5] 1 (r1146 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 2, 2, 2, 5] 0 (r1150 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 5] 5) t
  exact u

private theorem r1153 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2, 6] 3
    ⟨5695, 572205, 22122702,
    -577500, 280043190, -9908640,
    823305420, 0, -37301040,
    570780, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 2, 6] 3 (r825 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 2, 2, 2, 6] 2 (r1123 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 2, 2, 2, 6] 1 (r1139 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 2, 2, 2, 6] 0 (r1147 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2, 6] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1154 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 6] 4
    ⟨98464, 6387215, 194022430,
    -9683100, 2023037646, -127509480,
    5140686852, 393120, -401289840,
    12262320, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 6] 4 (r866 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 6] 4 (r866 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 6] 4 (r866 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 5] 4 (r823 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 2, 2, 2, 6] 3 (r1153 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 2, 2, 2, 6] 2 (r1123 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 2, 2, 2, 6] 1 (r1139 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 2, 2, 2, 6] 0 (r1147 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 6] 4) t
  exact u

private theorem r1155 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2, 7] 2
    ⟨15, 4041, 315840,
    -2100, 8182440, -74340,
    61416180, 0, -570780,
    0, 77855400⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 2, 7] 2 (r827 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 2, 2, 7] 1 (r1125 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 2, 2, 7] 0 (r1140 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2, 7] 2) t
  exact u

private theorem r1156 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 7] 3
    ⟨442, 58461, 3146382,
    -63315, 62868330, -1528380,
    391219920, 0, -9124920,
    95760, 432085500⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 7] 3 (r868 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 7] 3 (r868 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 7] 3 (r868 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 6] 3 (r825 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 2, 2, 7] 2 (r1155 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 2, 2, 7] 1 (r1125 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 2, 2, 7] 0 (r1140 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 7] 3) t
  exact u

private theorem r1157 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2, 8] 1
    ⟨0, 14, 2800,
    0, 148680, 0,
    2283120, 0, 0,
    0, 7393680⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 2, 8] 1 (r829 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 2, 2, 8] 0 (r1126 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2, 8] 1) t
  exact u

private theorem r1158 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 8] 2
    ⟨1, 338, 34615,
    -189, 1259580, -8820,
    15024240, 0, -95760,
    0, 40665240⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 8] 2 (r870 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 8] 2 (r870 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 8] 2 (r870 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 7] 2 (r827 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 2, 2, 8] 1 (r1157 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 2, 2, 8] 0 (r1126 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 8] 2) t
  exact u

private theorem r1159 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 2, 9] 0
    ⟨0, 0, 13,
    0, 1755, 0,
    54990, 0, 0,
    0, 365040⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 2, 9] 0 (r830 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 2, 9] 0) t
  exact u

private theorem r1160 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 9] 1
    ⟨0, 1, 252,
    0, 17640, 0,
    383040, 0, 0,
    0, 1988280⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 9] 1 (r872 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 9] 1 (r872 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 9] 1 (r872 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 8] 1 (r829 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 2, 2, 9] 0 (r1159 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 9] 1) t
  exact u

private theorem r1161 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 2, 10] 0
    ⟨0, 0, 1,
    0, 171, 0,
    7110, 0, 0,
    0, 67320⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 2, 10] 0 (r874 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 2, 10] 0 (r874 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 1, 10] 0 (r874 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 9] 0 (r830 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 2, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1162 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 2] 9
    ⟨58198422524916, -354453894560925, 227562452756114,
    355266336780180, -74026596932946, -193059526146480,
    11269705276620, -28549382359680, 16656996686400,
    11200054420800, -598326601320⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 2] 9 (r832 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 0, 2, 2, 2] 8 (r1128 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 0, 2, 2, 2] 7 (r1142 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 0, 2, 2, 2] 6 (r1149 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 0, 2, 2, 2] 5 (r1152 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 0, 2, 2, 2] 4 (r1154 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 0, 2, 2, 2] 3 (r1156 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 0, 2, 2, 2] 2 (r1158 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 0, 2, 2, 2] 1 (r1160 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 0, 2, 2, 2] 0 (r1161 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 2] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1163 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 2] 10
    ⟨586235301872745, -3880768154296670, 2652002820415144,
    4368649111441965, -928650169234200, -2603118580496280,
    155042782858152, -422410105845000, 253032900075900,
    170628547420800, -9304267859460⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 2] 10 (r877 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 2] 10 (r877 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 1] 10 (r877 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 0, 2, 2, 2] 9 (r1162 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 0, 2, 2, 2] 8 (r1128 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 0, 2, 2, 2] 7 (r1142 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 0, 2, 2, 2] 6 (r1149 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 0, 2, 2, 2] 5 (r1152 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 0, 2, 2, 2] 4 (r1154 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 0, 2, 2, 2] 3 (r1156 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 0, 2, 2, 2] 2 (r1158 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 0, 2, 2, 2] 1 (r1160 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 0, 2, 2, 2] 0 (r1161 P)
    (done_row P))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 2] 10) t
  exact u

private theorem r1164 : Row P [0, 0, 0, 0, 2, 2, 3, 3, 3, 3] 0
    ⟨24, 3408, 0,
    43128, 0, 0,
    0, 35448, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 1, 2, 3, 3, 3, 3] 0 (r879 P)
    (prepend_row 1 [0, 0, 0, 2, 1, 3, 3, 3, 3] 0 (r879 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 2, 3, 3, 3] 0 (r807 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 2, 3, 3] 0 (r807 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3, 2, 3] 0 (r807 P)
    (prepend_row 1 [0, 0, 0, 2, 2, 3, 3, 3, 2] 0 (r807 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 2, 2, 3, 3, 3, 3] 0) t
  exact u

private theorem r1165 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 3, 3] 2
    ⟨21984, 1230828, 0,
    7477848, 0, 0,
    0, 2746968, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 3, 3, 3] 2 (r834 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 2, 2, 3, 3, 3] 1 (r1130 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 2, 2, 3, 3, 3] 0 (r1164 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 3, 3] 2) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1166 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 3, 3] 3
    ⟨304140, 10640130, 56280,
    43192380, 0, 441840,
    0, 9323580, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 3, 3] 3 (r882 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 3, 3] 3 (r882 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 3] 3 (r809 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 2, 3] 3 (r809 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 2] 3 (r809 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 2, 2, 3, 3, 3] 2 (r1165 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 2, 2, 3, 3, 3] 1 (r1130 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 2, 2, 3, 3, 3] 0 (r1164 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 3, 3] 3) t
  exact u

private theorem r1167 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 3, 4] 1
    ⟨168, 27076, 197120,
    353556, 0, 1290240,
    0, 272916, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 3, 3, 4] 1 (r836 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 2, 3, 3, 4] 0 (r1131 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 3, 4] 1) t
  exact u

private theorem r1168 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 3, 4] 2
    ⟨3690, 286280, 1508080,
    2316300, 0, 6881280,
    0, 1139460, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 3, 4] 2 (r884 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 3, 4] 2 (r884 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 4] 2 (r811 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 2, 4] 2 (r811 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 3] 2 (r834 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 2, 3, 3, 4] 1 (r1167 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 2, 3, 3, 4] 0 (r1131 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 3, 4] 2) t
  exact u

private theorem r1169 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 3, 5] 0
    ⟨0, 260, 8632,
    8372, 74828, 94536,
    0, 12402, 160680,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 3, 3, 5] 0 (r837 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 3, 5] 0) t
  exact u

private theorem r1170 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 3, 5] 1
    ⟨20, 4192, 77000,
    64554, 486780, 531720,
    0, 56700, 758520,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 3, 5] 1 (r886 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 3, 5] 1 (r886 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 5] 1 (r813 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 2, 5] 1 (r813 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 4] 1 (r836 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 3, 3, 5] 0 (r1169 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 3, 5] 1) t
  exact u

private theorem r1171 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 3, 6] 0
    ⟨0, 30, 1740,
    1088, 31700, 20100,
    103980, 1770, 72060,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 3, 6] 0 (r888 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 3, 6] 0 (r888 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 3, 6] 0 (r814 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 2, 6] 0 (r814 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 5] 0 (r837 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 3, 6] 0) t
  exact u

private theorem r1172 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 3, 3] 5
    ⟨203371260, 3098412920, 236104960,
    1736657482, -36064700, 1065825600,
    1455720, -2012100720, -55880160,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 3, 3] 5 (r839 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 2, 2, 3, 3] 4 (r1133 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 2, 2, 3, 3] 3 (r1166 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 2, 2, 3, 3] 2 (r1168 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 2, 2, 3, 3] 1 (r1170 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 2, 2, 3, 3] 0 (r1171 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 3, 3] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1173 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 3, 3] 6
    ⟨2240394020, 23317031168, 3768622480,
    -4505741444, -760354280, 12404490280,
    53939480, -13859457360, -886017720,
    12054000, -736400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 3, 3] 6 (r891 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 3, 3] 6 (r891 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 3] 6 (r816 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 2] 6 (r816 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 2, 2, 3, 3] 5 (r1172 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 2, 2, 3, 3] 4 (r1133 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 2, 2, 3, 3] 3 (r1166 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 2, 2, 3, 3] 2 (r1168 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 2, 2, 3, 3] 1 (r1170 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 2, 2, 3, 3] 0 (r1171 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 3, 3] 6) t
  exact u

private theorem r1174 : Row P [0, 0, 0, 0, 1, 2, 2, 3, 4, 4] 0
    ⟨0, 390, 8138,
    14066, 0, 133536,
    0, 24804, 0,
    80340, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 2, 3, 4, 4] 0 (r840 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 2, 3, 4, 4] 0) t
  exact u

private theorem r1175 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 4, 4] 1
    ⟨30, 6120, 69510,
    106890, 0, 740880,
    0, 113400, 0,
    379260, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 4, 4] 1 (r893 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 4, 4] 1 (r893 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 4, 4] 1 (r818 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 4] 1 (r836 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 4, 3] 1 (r836 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 2, 3, 4, 4] 0 (r1174 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 4, 4] 1) t
  exact u

private theorem r1176 : Row P [0, 0, 0, 0, 0, 2, 2, 3, 4, 5] 0
    ⟨0, 60, 2171,
    2596, 13685, 40914,
    0, 5310, 47250,
    36030, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 3, 4, 5] 0 (r895 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 3, 4, 5] 0 (r895 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 2, 4, 5] 0 (r819 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 5] 0 (r837 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 4, 4] 0 (r840 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 3, 4, 5] 0) t
  exact u

private theorem r1177 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 3, 4] 4
    ⟨2741050, 104694510, 641965646,
    264441436, -191590, 1014795684,
    0, -111247920, -661500,
    22251180, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 3, 4] 4 (r842 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 2, 2, 3, 4] 3 (r1135 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 2, 2, 3, 4] 2 (r1168 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 2, 2, 3, 4] 1 (r1175 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 2, 2, 3, 4] 0 (r1176 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 3, 4] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1178 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 3, 4] 5
    ⟨34641500, 918521840, 4964050644,
    1257739014, -6830600, 5070037476,
    270060, -917501340, -17658900,
    298661160, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 3, 4] 5 (r898 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 3, 4] 5 (r898 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 4] 5 (r821 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 3] 5 (r839 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 2, 2, 3, 4] 4 (r1177 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 2, 2, 3, 4] 3 (r1135 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 2, 2, 3, 4] 2 (r1168 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 2, 2, 3, 4] 1 (r1175 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 2, 2, 3, 4] 0 (r1176 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 3, 4] 5) t
  exact u

private theorem r1179 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 3, 5] 3
    ⟨20876, 1812120, 32013394,
    9328214, 177064090, 81275796,
    0, -2477160, 121356900,
    504420, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 3, 5] 3 (r844 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 2, 2, 3, 5] 2 (r1137 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 2, 2, 3, 5] 1 (r1170 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 2, 2, 3, 5] 0 (r1176 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 3, 5] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1180 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 3, 5] 4
    ⟨336884, 18624930, 264608232,
    57378930, 1220472456, 434803152,
    0, -25061652, 564734688,
    10736880, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 3, 5] 4 (r901 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 3, 5] 4 (r901 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 5] 4 (r823 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 4] 4 (r842 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 2, 2, 3, 5] 3 (r1179 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 2, 2, 3, 5] 2 (r1137 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 2, 2, 3, 5] 1 (r1170 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 2, 2, 3, 5] 0 (r1176 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 3, 5] 4) t
  exact u

private theorem r1181 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 3, 6] 2
    ⟨75, 17715, 737940,
    180068, 10934000, 3120600,
    34114080, -24780, 11805360,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 3, 6] 2 (r846 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 2, 3, 6] 1 (r1139 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 2, 3, 6] 0 (r1171 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 3, 6] 2) t
  exact u

private theorem r1182 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 3, 6] 3
    ⟨2016, 231315, 6802404,
    1335124, 79015090, 18180456,
    208850460, -381360, 57594600,
    125160, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 3, 6] 3 (r903 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 3, 6] 3 (r903 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 6] 3 (r825 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 5] 3 (r844 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 2, 3, 6] 2 (r1181 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 2, 3, 6] 1 (r1139 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 2, 3, 6] 0 (r1171 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 3, 6] 3) t
  exact u

private theorem r1183 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 3, 7] 1
    ⟨0, 84, 9660,
    2100, 322560, 74340,
    2654820, 0, 570780,
    0, 3225600⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 3, 7] 1 (r848 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 2, 3, 7] 0 (r1140 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 3, 7] 1) t
  exact u

private theorem r1184 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 3, 7] 2
    ⟨6, 1778, 107520,
    19746, 2511460, 479920,
    16542680, -2940, 2887080,
    0, 17571400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 3, 7] 2 (r905 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 3, 7] 2 (r905 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 7] 2 (r827 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 6] 2 (r846 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 2, 3, 7] 1 (r1183 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 2, 3, 7] 0 (r1140 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 3, 7] 2) t
  exact u

private theorem r1185 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 3, 8] 0
    ⟨0, 0, 65,
    13, 5720, 1170,
    103350, 0, 18330,
    0, 316680⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 3, 8] 0 (r849 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 3, 8] 0) t
  exact u

private theorem r1186 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 3, 8] 1
    ⟨0, 7, 1085,
    189, 50820, 8820,
    662760, 0, 95760,
    0, 1708560⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 3, 8] 1 (r907 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 3, 8] 1 (r907 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 8] 1 (r829 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 7] 1 (r848 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 2, 3, 8] 0 (r1185 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 3, 8] 1) t
  exact u

private theorem r1187 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 3, 9] 0
    ⟨0, 0, 6,
    1, 695, 114,
    17700, 0, 2370,
    0, 86280⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 3, 9] 0 (r909 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 3, 9] 0 (r909 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 2, 9] 0 (r830 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 8] 0 (r849 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 3, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1188 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 3] 8
    ⟨1508172721104, 498354574900, 5009496519916,
    -17053466071614, -1484257677070, 4828712369964,
    192973859400, 4053893258520, -681059328180,
    136908920400, -7688787120⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 3] 8 (r851 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 0, 2, 2, 3] 7 (r1142 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 0, 2, 2, 3] 6 (r1173 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 0, 2, 2, 3] 5 (r1178 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 0, 2, 2, 3] 4 (r1180 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 0, 2, 2, 3] 3 (r1182 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 0, 2, 2, 3] 2 (r1184 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 0, 2, 2, 3] 1 (r1186 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 0, 2, 2, 3] 0 (r1187 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 3] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1189 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 3] 9
    ⟨15674593435620, -18722137729260, 61453972731718,
    -134018752417802, -19927313833756, 32970482884220,
    2930814569620, 40526423760312, -5948781252204,
    2459514153600, -140888970040⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 3] 9 (r912 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 3] 9 (r912 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 2] 9 (r832 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 0, 2, 2, 3] 8 (r1188 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 0, 2, 2, 3] 7 (r1142 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 0, 2, 2, 3] 6 (r1173 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 0, 2, 2, 3] 5 (r1178 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 0, 2, 2, 3] 4 (r1180 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 0, 2, 2, 3] 3 (r1182 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 0, 2, 2, 3] 2 (r1184 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 0, 2, 2, 3] 1 (r1186 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 0, 2, 2, 3] 0 (r1187 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 3] 9) t
  exact u

private theorem r1190 : Row P [0, 0, 0, 0, 0, 2, 2, 4, 4, 4] 0
    ⟨0, 90, 2310,
    4110, 0, 49680,
    0, 10620, 0,
    33660, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 2, 4, 4, 4] 0 (r914 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 1, 4, 4, 4] 0 (r914 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 4, 4] 0 (r840 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 3, 4] 0 (r840 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 4, 4, 3] 0 (r840 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 2, 4, 4, 4] 0) t
  exact u

private theorem r1191 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 4, 4] 3
    ⟨30810, 2593860, 28286790,
    19641090, 0, 176616720,
    0, -4954320, 0,
    138233340, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 4, 4] 3 (r853 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 2, 2, 4, 4] 2 (r1144 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 2, 2, 4, 4] 1 (r1175 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 2, 2, 4, 4] 0 (r1190 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 4, 4] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1192 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 4, 4] 4
    ⟨490300, 26141310, 227327548,
    130642638, -38290, 1044696240,
    0, -50672160, -154560,
    748027644, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 4, 4] 4 (r917 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 4, 4] 4 (r917 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 4] 4 (r842 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 3] 4 (r842 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 2, 2, 4, 4] 3 (r1191 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 2, 2, 4, 4] 2 (r1144 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 2, 2, 4, 4] 1 (r1175 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 2, 2, 4, 4] 0 (r1190 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 4, 4] 4) t
  exact u

private theorem r1193 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 4, 5] 2
    ⟨150, 34275, 888986,
    549556, 4646810, 9633204,
    0, -74340, 12152700,
    12309780, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 4, 5] 2 (r855 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 2, 4, 5] 1 (r1146 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 2, 4, 5] 0 (r1176 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 4, 5] 2) t
  exact u

private theorem r1194 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 4, 5] 3
    ⟨3941, 434511, 7884800,
    4269174, 32501560, 59830596,
    0, -1144080, 63110460,
    65680356, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 4, 5] 3 (r919 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 4, 5] 3 (r919 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 5] 3 (r844 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 4] 3 (r853 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 2, 4, 5] 2 (r1193 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 2, 4, 5] 1 (r1146 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 2, 4, 5] 0 (r1176 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 4, 5] 3) t
  exact u

private theorem r1195 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 4, 6] 1
    ⟨0, 210, 16002,
    8400, 285390, 297360,
    1042020, 0, 1141560,
    570780, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 4, 6] 1 (r857 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 2, 4, 6] 0 (r1147 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 4, 6] 1) t
  exact u

private theorem r1196 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 4, 6] 2
    ⟨15, 4285, 170156,
    80486, 2132690, 1977024,
    6269340, -11760, 5947200,
    3012240, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 4, 6] 2 (r921 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 4, 6] 2 (r921 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 6] 2 (r846 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 5] 2 (r855 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 2, 4, 6] 1 (r1195 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 2, 4, 6] 0 (r1147 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 4, 6] 2) t
  exact u

private theorem r1197 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 4, 7] 0
    ⟨0, 0, 143,
    65, 7995, 5850,
    85020, 0, 54990,
    18330, 97500⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 4, 7] 0 (r858 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 4, 7] 0) t
  exact u

private theorem r1198 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 4, 7] 1
    ⟨0, 21, 2262,
    945, 67410, 44100,
    519120, 0, 287280,
    95760, 522900⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 4, 7] 1 (r923 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 4, 7] 1 (r923 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 7] 1 (r848 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 6] 1 (r857 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 2, 4, 7] 0 (r1197 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 4, 7] 1) t
  exact u

private theorem r1199 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 4, 8] 0
    ⟨0, 0, 16,
    6, 1295, 684,
    21810, 0, 9480,
    2370, 52620⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 4, 8] 0 (r925 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 4, 8] 0 (r925 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 8] 0 (r849 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 7] 0 (r858 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 4, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1200 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 4] 7
    ⟨23395022245, 269235276450, 2449908986294,
    -946102065741, -18769666580, -2588076607284,
    2057967240, 173089545300, -35942513880,
    436000548480, -54167820⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 4] 7 (r860 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 2, 2, 4] 6 (r1149 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 2, 2, 4] 5 (r1178 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 2, 2, 4] 4 (r1192 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 2, 2, 4] 3 (r1194 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 2, 2, 4] 2 (r1196 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 2, 2, 4] 1 (r1198 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 2, 2, 4] 0 (r1199 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 4] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1201 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 4] 8
    ⟨259540728244, 2059088563224, 19974254871970,
    -9068948109599, -281167279540, -22468859225036,
    36419101320, 1988574540120, -413311052280,
    4200696037944, -1302793380⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 4] 8 (r928 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 4] 8 (r928 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 3] 8 (r851 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 2, 2, 4] 7 (r1200 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 2, 2, 4] 6 (r1149 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 2, 2, 4] 5 (r1178 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 2, 2, 4] 4 (r1192 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 2, 2, 4] 3 (r1194 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 2, 2, 4] 2 (r1196 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 2, 2, 4] 1 (r1198 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 2, 2, 4] 0 (r1199 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 4] 8) t
  exact u

private theorem r1202 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 5, 5] 1
    ⟨0, 280, 17948,
    12600, 178668, 446040,
    0, 0, 1141560,
    1141560, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 5, 5] 1 (r862 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 2, 5, 5] 0 (r1150 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 5, 5] 1) t
  exact u

private theorem r1203 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 5, 5] 2
    ⟨20, 5662, 187712,
    121128, 1304268, 2979480,
    0, -17640, 5987688,
    6024480, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 5, 5] 2 (r930 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 5, 5] 2 (r930 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 5] 2 (r855 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 5, 4] 2 (r855 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 2, 5, 5] 1 (r1202 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 2, 5, 5] 0 (r1150 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 5, 5] 2) t
  exact u

private theorem r1204 : Row P [0, 0, 0, 0, 0, 1, 2, 2, 5, 6] 0
    ⟨0, 0, 195,
    130, 6409, 11700,
    25506, 0, 73320,
    54990, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 2, 5, 6] 0 (r863 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 2, 5, 6] 0) t
  exact u

private theorem r1205 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 5, 6] 1
    ⟨0, 35, 3010,
    1890, 52374, 88200,
    150948, 0, 383040,
    287280, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 5, 6] 1 (r932 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 5, 6] 1 (r932 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 6] 1 (r857 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 5, 5] 1 (r862 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 2, 5, 6] 0 (r1204 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 5, 6] 1) t
  exact u

private theorem r1206 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 5, 7] 0
    ⟨0, 0, 26,
    15, 1372, 1710,
    13086, 0, 16590,
    9480, 12420⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 5, 7] 0 (r934 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 5, 7] 0 (r934 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 7] 0 (r858 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 5, 6] 0 (r863 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 5, 7] 0) t
  exact u

private theorem r1207 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 5] 6
    ⟨239209460, 7097583150, 123556788656,
    -20172461610, 517669980772, -136665115020,
    13402116, 3103500960, -181832054460,
    21039359880, -173880⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 5] 6 (r865 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 2, 2, 5] 5 (r1152 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 2, 2, 5] 4 (r1180 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 2, 2, 5] 3 (r1194 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 2, 2, 5] 2 (r1203 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 2, 2, 5] 1 (r1205 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 2, 2, 5] 0 (r1206 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 5] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1208 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 5] 7
    ⟨2940610589, 64376053000, 1033520716172,
    -216164795490, 3809457390501, -1266888898128,
    306254592, 41513041080, -1520985057144,
    218922473280, -7211484⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 5] 7 (r937 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 5] 7 (r937 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 4] 7 (r860 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 2, 2, 5] 6 (r1207 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 2, 2, 5] 5 (r1152 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 2, 2, 5] 4 (r1180 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 2, 2, 5] 3 (r1194 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 2, 2, 5] 2 (r1203 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 2, 2, 5] 1 (r1205 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 2, 2, 5] 0 (r1206 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 5] 7) t
  exact u

private theorem r1209 : Row P [0, 0, 0, 0, 0, 0, 2, 2, 6, 6] 0
    ⟨0, 0, 30,
    20, 1226, 2280,
    6132, 0, 18960,
    14220, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 2, 6, 6] 0 (r939 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 1, 6, 6] 0 (r939 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 5, 6] 0 (r863 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 6, 5] 0 (r863 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 2, 6, 6] 0) t
  exact u

private theorem r1210 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 6] 5
    ⟨1648680, 101003425, 3085457270,
    -250098170, 31700450614, -3253376280,
    80126818548, 29685600, -10292296560,
    461863080, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 6] 5 (r867 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 2, 2, 6] 4 (r1154 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 2, 2, 6] 3 (r1182 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 2, 2, 6] 2 (r1196 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 2, 2, 6] 1 (r1205 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 2, 2, 6] 0 (r1209 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 6] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1211 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 6] 6
    ⟨23760415, 1041914020, 27217577114,
    -3077843475, 239739908736, -33026005600,
    538108901248, 506420460, -91145412540,
    5432646240, -19180⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 6] 6 (r942 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 6] 6 (r942 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 5] 6 (r865 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 2, 2, 6] 5 (r1210 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 2, 2, 6] 4 (r1154 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 2, 2, 6] 3 (r1182 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 2, 2, 6] 2 (r1196 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 2, 2, 6] 1 (r1205 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 2, 2, 6] 0 (r1209 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 6] 6) t
  exact u

private theorem r1212 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 7] 4
    ⟨7244, 914730, 48746996,
    -1924500, 958625332, -45706500,
    5928456996, 132300, -272921460,
    5612880, 6577051320⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 7] 4 (r869 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 2, 2, 7] 3 (r1156 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 2, 2, 7] 2 (r1184 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 2, 2, 7] 1 (r1198 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 2, 2, 7] 0 (r1206 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 7] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1213 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 7] 5
    ⟨136070, 11109640, 466118496,
    -29178800, 7539930504, -533014580,
    40227048692, 3723300, -2655363060,
    81600960, 39899731480⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 7] 5 (r944 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 7] 5 (r944 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 6] 5 (r867 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 2, 2, 7] 4 (r1212 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 2, 2, 7] 3 (r1156 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 2, 2, 7] 2 (r1184 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 2, 2, 7] 1 (r1198 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 2, 2, 7] 0 (r1206 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 7] 5) t
  exact u

private theorem r1214 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 8] 3
    ⟨16, 5205, 522599,
    -8421, 18697630, -387324,
    221473140, 0, -4176480,
    33180, 601832280⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 8] 3 (r871 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 2, 2, 8] 2 (r1158 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 2, 2, 8] 1 (r1186 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 2, 2, 8] 0 (r1199 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 8] 3) t
  exact u

private theorem r1215 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 8] 4
    ⟨514, 81790, 5669024,
    -183789, 156079287, -5741988,
    1529148348, 13608, -48197856,
    762720, 3611538504⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 8] 4 (r946 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 8] 4 (r946 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 7] 4 (r869 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 2, 2, 8] 3 (r1214 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 2, 2, 8] 2 (r1158 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 2, 2, 8] 1 (r1186 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 2, 2, 8] 0 (r1199 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 8] 4) t
  exact u

private theorem r1216 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 9] 2
    ⟨0, 15, 3696,
    -14, 254870, -1596,
    5497800, 0, -33180,
    0, 28616280⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 9] 2 (r873 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 2, 2, 9] 1 (r1160 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 2, 2, 9] 0 (r1187 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 9] 2) t
  exact u

private theorem r1217 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 9] 3
    ⟨1, 396, 49855,
    -686, 2342830, -39844,
    39103680, 0, -567420,
    3696, 169746780⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 9] 3 (r948 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 9] 3 (r948 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 8] 3 (r871 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 2, 2, 9] 2 (r1216 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 2, 2, 9] 1 (r1160 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 2, 2, 9] 0 (r1187 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 9] 3) t
  exact u

private theorem r1218 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 10] 1
    ⟨0, 0, 14,
    0, 2394, 0,
    99540, 0, 0,
    0, 942480⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 10] 1 (r875 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 2, 2, 10] 0 (r1161 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 10] 1) t
  exact u

private theorem r1219 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 10] 2
    ⟨0, 1, 301,
    -1, 26194, -140,
    746900, 0, -3696,
    0, 5522440⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 10] 2 (r950 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 10] 2 (r950 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 9] 2 (r873 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 2, 2, 10] 1 (r1218 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 2, 2, 10] 0 (r1161 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 10] 2) t
  exact u

private theorem r1220 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 2, 11] 0
    ⟨0, 0, 0,
    0, 13, 0,
    1326, 0, 0,
    0, 24180⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 2, 11] 0 (r876 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 2, 11] 0) t
  exact u

private theorem r1221 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 11] 1
    ⟨0, 0, 1,
    0, 210, 0,
    11088, 0, 0,
    0, 139860⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 11] 1 (r952 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 11] 1 (r952 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 10] 1 (r875 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 2, 2, 11] 0 (r1220 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 11] 1) t
  exact u

private theorem r1222 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 2, 12] 0
    ⟨0, 0, 0,
    0, 1, 0,
    126, 0, 0,
    0, 2940⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 2, 12] 0 (r954 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 1, 12] 0 (r954 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 11] 0 (r876 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 2, 12] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1223 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 2] 11
    ⟨11359020587712105, -88248910029646520, 65391573151623950,
    123238172285947950, -25274261823645436, -83135053770023640,
    4777448719351224, -16220657060435520, 9456835683556800,
    6393871883599200, -336584682685440⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 2] 11 (r878 P)
    (prepend_row 11 [2, 0, 0, 0, 0, 0, 0, 0, 2, 2] 10 (r1163 P)
    (prepend_row (-55) [3, 0, 0, 0, 0, 0, 0, 0, 2, 2] 9 (r1189 P)
    (prepend_row 165 [4, 0, 0, 0, 0, 0, 0, 0, 2, 2] 8 (r1201 P)
    (prepend_row (-330) [5, 0, 0, 0, 0, 0, 0, 0, 2, 2] 7 (r1208 P)
    (prepend_row 462 [6, 0, 0, 0, 0, 0, 0, 0, 2, 2] 6 (r1211 P)
    (prepend_row (-462) [7, 0, 0, 0, 0, 0, 0, 0, 2, 2] 5 (r1213 P)
    (prepend_row 330 [8, 0, 0, 0, 0, 0, 0, 0, 2, 2] 4 (r1215 P)
    (prepend_row (-165) [9, 0, 0, 0, 0, 0, 0, 0, 2, 2] 3 (r1217 P)
    (prepend_row 55 [10, 0, 0, 0, 0, 0, 0, 0, 2, 2] 2 (r1219 P)
    (prepend_row (-11) [11, 0, 0, 0, 0, 0, 0, 0, 2, 2] 1 (r1221 P)
    (prepend_row 1 [12, 0, 0, 0, 0, 0, 0, 0, 2, 2] 0 (r1222 P)
    (done_row P)))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 2] 11) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1224 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 2] 12
    ⟨117657824615961322, -965050298202163096, 745098014386175352,
    1443966743950495226, -301386153840857890, -1028257489137433632,
    60096210203675968, -209147143226798700, 124688694882157560,
    84542183031906600, -4522651599810736⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 2] 12 (r957 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 1] 12 (r957 P)
    (prepend_row 12 [1, 0, 0, 0, 0, 0, 0, 0, 2, 2] 11 (r1223 P)
    (prepend_row (-66) [2, 0, 0, 0, 0, 0, 0, 0, 2, 2] 10 (r1163 P)
    (prepend_row 220 [3, 0, 0, 0, 0, 0, 0, 0, 2, 2] 9 (r1189 P)
    (prepend_row (-495) [4, 0, 0, 0, 0, 0, 0, 0, 2, 2] 8 (r1201 P)
    (prepend_row 792 [5, 0, 0, 0, 0, 0, 0, 0, 2, 2] 7 (r1208 P)
    (prepend_row (-924) [6, 0, 0, 0, 0, 0, 0, 0, 2, 2] 6 (r1211 P)
    (prepend_row 792 [7, 0, 0, 0, 0, 0, 0, 0, 2, 2] 5 (r1213 P)
    (prepend_row (-495) [8, 0, 0, 0, 0, 0, 0, 0, 2, 2] 4 (r1215 P)
    (prepend_row 220 [9, 0, 0, 0, 0, 0, 0, 0, 2, 2] 3 (r1217 P)
    (prepend_row (-66) [10, 0, 0, 0, 0, 0, 0, 0, 2, 2] 2 (r1219 P)
    (prepend_row 12 [11, 0, 0, 0, 0, 0, 0, 0, 2, 2] 1 (r1221 P)
    (prepend_row (-1) [12, 0, 0, 0, 0, 0, 0, 0, 2, 2] 0 (r1222 P)
    (done_row P)))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 2] 12) t
  exact u

private theorem r1225 : Row P [0, 0, 0, 0, 1, 2, 3, 3, 3, 3] 1
    ⟨336, 47712, 0,
    603792, 0, 0,
    0, 496272, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 3, 3, 3, 3] 1 (r880 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 2, 3, 3, 3, 3] 0 (r1164 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 3, 3, 3] 1) t
  exact u

private theorem r1226 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 3, 3] 2
    ⟨6840, 465480, 0,
    3710280, 0, 0,
    0, 2125480, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 3, 3] 2 (r960 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 3] 2 (r834 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 3, 3] 2 (r834 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 2, 3] 2 (r834 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 3, 2] 2 (r834 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 2, 3, 3, 3, 3] 1 (r1225 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 2, 3, 3, 3, 3] 0 (r1164 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 3, 3] 2) t
  exact u

private theorem r1227 : Row P [0, 0, 0, 0, 1, 2, 3, 3, 3, 4] 0
    ⟨0, 780, 7020,
    24765, 0, 82680,
    0, 37245, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 2, 3, 3, 3, 4] 0 (r881 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 2, 3, 3, 3, 4] 0) t
  exact u

private theorem r1228 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 3, 4] 1
    ⟨60, 10770, 56280,
    168420, 0, 441840,
    0, 168420, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 3, 4] 1 (r962 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 4] 1 (r836 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 3, 4] 1 (r836 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 2, 4] 1 (r836 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 3, 3] 1 (r880 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 2, 3, 3, 3, 4] 0 (r1227 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 3, 4] 1) t
  exact u

private theorem r1229 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 3, 5] 0
    ⟨0, 120, 2820,
    4413, 20580, 34800,
    0, 7467, 47880,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 3, 5] 0 (r964 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 3, 5] 0 (r837 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 3, 5] 0 (r837 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 2, 5] 0 (r837 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 3, 4] 0 (r881 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 3, 5] 0) t
  exact u

private theorem r1230 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 3, 3] 4
    ⟨4865160, 160397040, 3337320,
    574488138, -288120, 26023200,
    0, 69991782, -670320,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 3, 3] 4 (r883 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 2, 3, 3, 3] 3 (r1166 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 2, 3, 3, 3] 2 (r1226 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 2, 3, 3, 3] 1 (r1228 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 2, 3, 3, 3] 0 (r1229 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 3, 3] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1231 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 3, 3] 5
    ⟨59199780, 1333473480, 67880820,
    3081955422, -10048500, 382343220,
    375900, -97066592, -17752980,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 3, 3] 5 (r967 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 3] 5 (r839 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 2, 3] 5 (r839 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 2] 5 (r839 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 2, 3, 3, 3] 4 (r1230 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 2, 3, 3, 3] 3 (r1166 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 2, 3, 3, 3] 2 (r1226 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 2, 3, 3, 3] 1 (r1228 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 2, 3, 3, 3] 0 (r1229 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 3, 3] 5) t
  exact u

private theorem r1232 : Row P [0, 0, 0, 0, 0, 2, 3, 3, 4, 4] 0
    ⟨0, 180, 2620,
    6910, 0, 41280,
    0, 12450, 0,
    15960, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 1, 3, 3, 4, 4] 0 (r969 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 2, 3, 4, 4] 0 (r840 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 2, 4, 4] 0 (r840 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 3, 4] 0 (r881 P)
    (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 4, 3] 0 (r881 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 2, 3, 3, 4, 4] 0) t
  exact u

private theorem r1233 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 3, 4] 3
    ⟨57300, 4270670, 22533840,
    32273360, 0, 97865040,
    0, 13521480, 0,
    223440, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 3, 4] 3 (r885 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 2, 3, 3, 4] 2 (r1168 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 2, 3, 3, 4] 1 (r1228 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 2, 3, 3, 4] 0 (r1232 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 3, 4] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1234 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 3, 4] 4
    ⟨865600, 40613140, 176258138,
    203433755, -56140, 549596936,
    0, 44671620, -176960,
    4712260, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 3, 4] 4 (r972 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 4] 4 (r842 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 2, 4] 4 (r842 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 3] 4 (r883 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 2, 3, 3, 4] 3 (r1233 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 2, 3, 3, 4] 2 (r1168 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 2, 3, 3, 4] 1 (r1228 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 2, 3, 3, 4] 0 (r1232 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 3, 4] 4) t
  exact u

private theorem r1235 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 3, 5] 2
    ⟨300, 61200, 1115520,
    906528, 7013580, 7488600,
    0, 745962, 10707480,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 3, 5] 2 (r887 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 3, 3, 5] 1 (r1170 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 3, 3, 5] 0 (r1229 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 3, 5] 2) t
  exact u

private theorem r1236 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 3, 5] 3
    ⟨7312, 718862, 9527462,
    6444347, 48000400, 43460704,
    0, 3105312, 54193160,
    109340, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 3, 5] 3 (r974 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 5] 3 (r844 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 2, 5] 3 (r844 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 4] 3 (r885 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 3, 3, 5] 2 (r1235 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 3, 3, 5] 1 (r1170 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 3, 3, 5] 0 (r1229 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 3, 5] 3) t
  exact u

private theorem r1237 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 3, 6] 1
    ⟨0, 420, 24360,
    15232, 443800, 281400,
    1455720, 24780, 1008840,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 3, 6] 1 (r889 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 3, 3, 6] 0 (r1171 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 3, 6] 1) t
  exact u

private theorem r1238 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 3, 6] 2
    ⟨30, 7660, 242900,
    127638, 3200820, 1715700,
    8733900, 115052, 5165580,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 3, 6] 2 (r976 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 6] 2 (r846 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 2, 6] 2 (r846 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 5] 2 (r887 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 3, 3, 6] 1 (r1237 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 3, 3, 6] 0 (r1171 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 3, 6] 2) t
  exact u

private theorem r1239 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 3, 7] 0
    ⟨0, 0, 260,
    143, 13260, 6760,
    118040, 585, 48360,
    0, 137800⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 3, 7] 0 (r890 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 3, 7] 0) t
  exact u

private theorem r1240 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 3, 7] 1
    ⟨0, 42, 3640,
    1674, 104300, 44240,
    719320, 2940, 250320,
    0, 736400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 3, 7] 1 (r978 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 7] 1 (r848 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 2, 7] 1 (r848 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 6] 1 (r889 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 3, 3, 7] 0 (r1239 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 3, 7] 1) t
  exact u

private theorem r1241 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 3, 8] 0
    ⟨0, 0, 30,
    13, 2140, 820,
    30020, 57, 8220,
    0, 73960⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 3, 8] 0 (r980 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 3, 8] 0 (r849 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 2, 8] 0 (r849 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 7] 0 (r890 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 3, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1242 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3, 3] 7
    ⟨39144039620, 343457357740, 106433176290,
    -350312306673, -27702772720, 324191056700,
    2867375980, -258196546902, -30895889220,
    1292644500, -76286560⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 3, 3] 7 (r892 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 2, 3, 3] 6 (r1173 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 2, 3, 3] 5 (r1231 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 2, 3, 3] 4 (r1234 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 2, 3, 3] 3 (r1236 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 2, 3, 3] 2 (r1238 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 2, 3, 3] 1 (r1240 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 2, 3, 3] 0 (r1241 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3, 3] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1243 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 3] 8
    ⟨424097900408, 2373370485248, 1398069629978,
    -4661571118337, -408973380200, 3093952013516,
    50624698740, -1461552799882, -343457376220,
    30409684200, -1829281440⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 3] 8 (r983 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 3] 8 (r851 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 2] 8 (r851 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 2, 3, 3] 7 (r1242 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 2, 3, 3] 6 (r1173 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 2, 3, 3] 5 (r1231 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 2, 3, 3] 4 (r1234 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 2, 3, 3] 3 (r1236 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 2, 3, 3] 2 (r1238 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 2, 3, 3] 1 (r1240 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 2, 3, 3] 0 (r1241 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 3] 8) t
  exact u

private theorem r1244 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 4, 4] 2
    ⟨450, 89280, 1005970,
    1506610, 0, 10535280,
    0, 1526700, 0,
    5465460, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 4, 4] 2 (r894 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 2, 3, 4, 4] 1 (r1175 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 2, 3, 4, 4] 0 (r1232 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 4, 4] 2) t
  exact u

private theorem r1245 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 4, 4] 3
    ⟨10770, 1024720, 8297240,
    10703490, 0, 61823790,
    0, 6743100, 0,
    28917630, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 4, 4] 3 (r986 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 4] 3 (r853 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 4] 3 (r885 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 3] 3 (r885 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 2, 3, 4, 4] 2 (r1244 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 2, 3, 4, 4] 1 (r1175 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 2, 3, 4, 4] 0 (r1232 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 4, 4] 3) t
  exact u

private theorem r1246 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 4, 5] 1
    ⟨0, 840, 30394,
    36344, 191590, 572796,
    0, 74340, 661500,
    504420, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 4, 5] 1 (r896 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 3, 4, 5] 0 (r1176 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 4, 5] 1) t
  exact u

private theorem r1247 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 4, 5] 2
    ⟨60, 14753, 288162,
    300811, 1327970, 3481604,
    0, 354900, 3420340,
    2637460, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 4, 5] 2 (r988 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 5] 2 (r855 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 5] 2 (r887 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 4] 2 (r894 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 3, 4, 5] 1 (r1246 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 3, 4, 5] 0 (r1176 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 4, 5] 2) t
  exact u

private theorem r1248 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 4, 6] 0
    ⟨0, 0, 455,
    455, 12090, 18681,
    45825, 2340, 63375,
    24180, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 4, 6] 0 (r897 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 4, 6] 0) t
  exact u

private theorem r1249 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 4, 6] 1
    ⟨0, 105, 5964,
    5194, 89950, 119616,
    270060, 11760, 327600,
    125160, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 4, 6] 1 (r990 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 6] 1 (r857 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 6] 1 (r889 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 5] 1 (r896 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 3, 4, 6] 0 (r1248 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 4, 6] 1) t
  exact u

private theorem r1250 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 4, 7] 0
    ⟨0, 0, 66,
    51, 2925, 2839,
    23225, 285, 16125,
    4110, 22600⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 4, 7] 0 (r992 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 4, 7] 0 (r858 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 7] 0 (r890 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 6] 0 (r897 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 4, 7] 0) t
  exact u

private theorem r1251 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3, 4] 6
    ⟨590547300, 14354440030, 81419536226,
    9184614831, -311500350, 61140146074,
    23980250, -20045419590, -794277750,
    9261622860, -316400⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 3, 4] 6 (r899 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 2, 3, 4] 5 (r1178 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 2, 3, 4] 4 (r1234 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 2, 3, 4] 3 (r1245 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 2, 3, 4] 2 (r1247 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 2, 3, 4] 1 (r1249 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 2, 3, 4] 0 (r1250 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3, 4] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1252 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 4] 7
    ⟨6976336290, 121874018042, 661889684708,
    -28715089256, -5379138870, 250791255141,
    546061600, -143207980230, -10644743200,
    95716419260, -13063540⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 4] 7 (r995 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 4] 7 (r860 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 3] 7 (r892 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 2, 3, 4] 6 (r1251 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 2, 3, 4] 5 (r1178 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 2, 3, 4] 4 (r1234 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 2, 3, 4] 3 (r1245 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 2, 3, 4] 2 (r1247 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 2, 3, 4] 1 (r1249 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 2, 3, 4] 0 (r1250 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 4] 7) t
  exact u

private theorem r1253 : Row P [0, 0, 0, 0, 0, 1, 2, 3, 5, 5] 0
    ⟨0, 0, 520,
    650, 7696, 25896,
    0, 3510, 55536,
    48360, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 3, 5, 5] 0 (r900 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 3, 5, 5] 0) t
  exact u

private theorem r1254 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 5, 5] 1
    ⟨0, 140, 6664,
    7392, 55524, 165480,
    0, 17640, 287112,
    250320, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 5, 5] 1 (r997 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 5, 5] 1 (r862 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 5] 1 (r896 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 5, 4] 1 (r896 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 3, 5, 5] 0 (r1253 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 5, 5] 1) t
  exact u

private theorem r1255 : Row P [0, 0, 0, 0, 0, 0, 2, 3, 5, 6] 0
    ⟨0, 0, 90,
    95, 2315, 5109,
    6699, 570, 18591,
    12330, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 3, 5, 6] 0 (r999 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 2, 5, 6] 0 (r863 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 6] 0 (r897 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 5, 5] 0 (r900 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 3, 5, 6] 0) t
  exact u

private theorem r1256 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3, 5] 5
    ⟨5615848, 291969580, 4197225200,
    659322580, 19106208310, 5428913406,
    93786, -613405380, 7090133274,
    404485620, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 3, 5] 5 (r902 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 2, 3, 5] 4 (r1180 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 2, 3, 5] 3 (r1236 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 2, 3, 5] 2 (r1247 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 2, 3, 5] 1 (r1254 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 2, 3, 5] 0 (r1255 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3, 5] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1257 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 5] 6
    ⟨76570956, 2810724700, 35380132186,
    2718184805, 139241446518, 25173646182,
    3600254, -4872496650, 28832256958,
    4720287460, -42560⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 5] 6 (r1002 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 5] 6 (r865 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 4] 6 (r899 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 2, 3, 5] 5 (r1256 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 2, 3, 5] 4 (r1180 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 2, 3, 5] 3 (r1236 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 2, 3, 5] 2 (r1247 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 2, 3, 5] 1 (r1254 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 2, 3, 5] 0 (r1255 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 5] 6) t
  exact u

private theorem r1258 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3, 6] 4
    ⟨32922, 3592170, 104965560,
    17175410, 1203055070, 236933214,
    3168951114, -11162760, 760483626,
    7336980, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 3, 6] 4 (r904 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 2, 3, 6] 3 (r1182 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 2, 3, 6] 2 (r1238 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 2, 3, 6] 1 (r1249 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 2, 3, 6] 0 (r1255 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3, 6] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1259 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 6] 5
    ⟨574238, 40184480, 946170960,
    103033280, 9033678696, 1261764588,
    20860400652, -100295860, 3540330444,
    105824460, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 6] 5 (r1005 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 6] 5 (r867 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 5] 5 (r902 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 2, 3, 6] 4 (r1258 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 2, 3, 6] 3 (r1182 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 2, 3, 6] 2 (r1238 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 2, 3, 6] 1 (r1249 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 2, 3, 6] 0 (r1255 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 6] 5) t
  exact u

private theorem r1260 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3, 7] 3
    ⟨96, 27230, 1615684,
    268104, 37199610, 6435506,
    244147750, -128310, 39159750,
    57540, 260103200⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 3, 7] 3 (r906 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 2, 3, 7] 2 (r1184 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 2, 3, 7] 1 (r1240 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 2, 3, 7] 0 (r1250 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3, 7] 3) t
  exact u

private theorem r1261 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 7] 4
    ⟨2794, 385600, 16213894,
    2008001, 292176030, 38274606,
    1620873674, -1399902, 195659458,
    1312360, 1548077440⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 7] 4 (r1007 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 7] 4 (r869 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 6] 4 (r904 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 2, 3, 7] 3 (r1260 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 2, 3, 7] 2 (r1184 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 2, 3, 7] 1 (r1240 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 2, 3, 7] 0 (r1250 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 7] 4) t
  exact u

private theorem r1262 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3, 8] 2
    ⟨0, 105, 15855,
    2653, 732340, 120820,
    9521120, -798, 1321320,
    0, 24592960⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 3, 8] 2 (r908 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 2, 3, 8] 1 (r1186 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 2, 3, 8] 0 (r1241 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3, 8] 2) t
  exact u

private theorem r1263 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 8] 3
    ⟨7, 2417, 192122,
    25582, 6184920, 803859,
    64147300, -13188, 6908300,
    7910, 144703160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 8] 3 (r1009 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 8] 3 (r871 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 7] 3 (r906 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 2, 3, 8] 2 (r1262 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 2, 3, 8] 1 (r1186 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 2, 3, 8] 0 (r1241 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 8] 3) t
  exact u

private theorem r1264 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3, 9] 1
    ⟨0, 0, 84,
    14, 9730, 1596,
    247800, 0, 33180,
    0, 1207920⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 3, 9] 1 (r910 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 2, 3, 9] 0 (r1187 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3, 9] 1) t
  exact u

private theorem r1265 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 9] 2
    ⟨0, 8, 1547,
    216, 93730, 12404,
    1712340, -70, 179480,
    0, 7021560⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 9] 2 (r1011 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 9] 2 (r873 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 8] 2 (r908 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 2, 3, 9] 1 (r1264 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 2, 3, 9] 0 (r1187 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 9] 2) t
  exact u

private theorem r1266 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 3, 10] 0
    ⟨0, 0, 0,
    0, 78, 13,
    4745, 0, 663,
    0, 41080⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 3, 10] 0 (r911 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 3, 10] 0) t
  exact u

private theorem r1267 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 10] 1
    ⟨0, 0, 7,
    1, 1022, 140,
    34300, 0, 3696,
    0, 235760⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 10] 1 (r1013 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 10] 1 (r875 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 9] 1 (r910 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 2, 3, 10] 0 (r1266 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 10] 1) t
  exact u

private theorem r1268 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 3, 11] 0
    ⟨0, 0, 0,
    0, 7, 1,
    539, 0, 63,
    0, 6160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 3, 11] 0 (r1015 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 2, 11] 0 (r876 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 10] 0 (r911 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 3, 11] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1269 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 3] 10
    ⟨295815259661964, -747017588330160, 1531838827172640,
    -2347489280529435, -559988668004738, 374105022372466,
    96031585723934, 1090830010226670, -118642654298322,
    101975489519400, -5640767750240⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 3] 10 (r913 P)
    (prepend_row 10 [2, 0, 0, 0, 0, 0, 0, 0, 2, 3] 9 (r1189 P)
    (prepend_row (-45) [3, 0, 0, 0, 0, 0, 0, 0, 2, 3] 8 (r1243 P)
    (prepend_row 120 [4, 0, 0, 0, 0, 0, 0, 0, 2, 3] 7 (r1252 P)
    (prepend_row (-210) [5, 0, 0, 0, 0, 0, 0, 0, 2, 3] 6 (r1257 P)
    (prepend_row 252 [6, 0, 0, 0, 0, 0, 0, 0, 2, 3] 5 (r1259 P)
    (prepend_row (-210) [7, 0, 0, 0, 0, 0, 0, 0, 2, 3] 4 (r1261 P)
    (prepend_row 120 [8, 0, 0, 0, 0, 0, 0, 0, 2, 3] 3 (r1263 P)
    (prepend_row (-45) [9, 0, 0, 0, 0, 0, 0, 0, 2, 3] 2 (r1265 P)
    (prepend_row 10 [10, 0, 0, 0, 0, 0, 0, 0, 2, 3] 1 (r1267 P)
    (prepend_row (-1) [11, 0, 0, 0, 0, 0, 0, 0, 2, 3] 0 (r1268 P)
    (done_row P))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 3] 10) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1270 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 3] 11
    ⟨3123733359058158, -11422702862543280, 17942827947049852,
    -15183672507359356, -6912951235011220, -1329063907854242,
    1267435847980596, 10005390846909150, -621617731735364,
    1457060348135700, -81844926922080⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 3] 11 (r1018 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 2] 11 (r878 P)
    (prepend_row 11 [1, 0, 0, 0, 0, 0, 0, 0, 2, 3] 10 (r1269 P)
    (prepend_row (-55) [2, 0, 0, 0, 0, 0, 0, 0, 2, 3] 9 (r1189 P)
    (prepend_row 165 [3, 0, 0, 0, 0, 0, 0, 0, 2, 3] 8 (r1243 P)
    (prepend_row (-330) [4, 0, 0, 0, 0, 0, 0, 0, 2, 3] 7 (r1252 P)
    (prepend_row 462 [5, 0, 0, 0, 0, 0, 0, 0, 2, 3] 6 (r1257 P)
    (prepend_row (-462) [6, 0, 0, 0, 0, 0, 0, 0, 2, 3] 5 (r1259 P)
    (prepend_row 330 [7, 0, 0, 0, 0, 0, 0, 0, 2, 3] 4 (r1261 P)
    (prepend_row (-165) [8, 0, 0, 0, 0, 0, 0, 0, 2, 3] 3 (r1263 P)
    (prepend_row 55 [9, 0, 0, 0, 0, 0, 0, 0, 2, 3] 2 (r1265 P)
    (prepend_row (-11) [10, 0, 0, 0, 0, 0, 0, 0, 2, 3] 1 (r1267 P)
    (prepend_row 1 [11, 0, 0, 0, 0, 0, 0, 0, 2, 3] 0 (r1268 P)
    (done_row P))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 3] 11) t
  exact u

private theorem r1271 : Row P [0, 0, 0, 0, 0, 1, 2, 4, 4, 4] 1
    ⟨0, 1260, 32340,
    57540, 0, 695520,
    0, 148680, 0,
    471240, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 4, 4, 4] 1 (r915 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 2, 4, 4, 4] 0 (r1190 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 4, 4, 4] 1) t
  exact u

private theorem r1272 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 4, 4] 2
    ⟨90, 21510, 294210,
    464940, 0, 4099410,
    0, 726180, 0,
    2450070, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 4, 4] 2 (r1020 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 4] 2 (r894 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 3, 4] 2 (r894 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 4, 3] 2 (r894 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 2, 4, 4, 4] 1 (r1271 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 2, 4, 4, 4] 0 (r1190 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 4, 4] 2) t
  exact u

private theorem r1273 : Row P [0, 0, 0, 0, 0, 1, 2, 4, 4, 5] 0
    ⟨0, 0, 650,
    1040, 5460, 32526,
    0, 7020, 30030,
    33618, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 2, 4, 4, 5] 0 (r916 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 2, 4, 4, 5] 0) t
  exact u

private theorem r1274 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 4, 5] 1
    ⟨0, 210, 7952,
    11382, 38290, 196560,
    0, 35280, 154560,
    172956, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 4, 5] 1 (r1022 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 5] 1 (r896 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 3, 5] 1 (r896 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 4, 4] 1 (r915 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 2, 4, 4, 5] 0 (r1273 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 4, 5] 1) t
  exact u

private theorem r1275 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 4, 6] 0
    ⟨0, 0, 120,
    150, 2640, 6456,
    8610, 1140, 15180,
    7938, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 4, 6] 0 (r1024 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 6] 0 (r897 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 3, 6] 0 (r897 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 4, 5] 0 (r916 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 4, 6] 0) t
  exact u

private theorem r1276 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 4, 4] 5
    ⟨8165580, 408891850, 3602905880,
    1728219150, -2834790, 15321091884,
    120540, -1268262240, -11379480,
    11877463332, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 4, 4] 5 (r918 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 2, 4, 4] 4 (r1192 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 2, 4, 4] 3 (r1245 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 2, 4, 4] 2 (r1272 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 2, 4, 4] 1 (r1274 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 2, 4, 4] 0 (r1275 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 4, 4] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1277 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 4, 4] 6
    ⟨109999260, 3865850730, 29703149658,
    10341105768, -63014700, 94588081810,
    4621610, -10448921910, -195666660,
    71661757644, -54950⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 4, 4] 6 (r1027 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 4] 6 (r899 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 3] 6 (r899 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 2, 4, 4] 5 (r1276 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 2, 4, 4] 4 (r1192 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 2, 4, 4] 3 (r1245 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 2, 4, 4] 2 (r1272 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 2, 4, 4] 1 (r1274 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 2, 4, 4] 0 (r1275 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 4, 4] 6) t
  exact u

private theorem r1278 : Row P [0, 0, 0, 0, 0, 0, 2, 4, 5, 5] 0
    ⟨0, 0, 140,
    210, 1672, 8436,
    0, 1710, 11196,
    11196, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 1, 4, 5, 5] 0 (r1029 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 5, 5] 0 (r900 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 4, 5] 0 (r916 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 5, 4] 0 (r916 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 2, 4, 5, 5] 0) t
  exact u

private theorem r1279 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 4, 5] 4
    ⟨64297, 6731832, 121414286,
    59525949, 494390932, 868781928,
    0, -33926760, 925451856,
    1005160716, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 4, 5] 4 (r920 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 2, 4, 5] 3 (r1194 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 2, 4, 5] 2 (r1247 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 2, 4, 5] 1 (r1274 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 2, 4, 5] 0 (r1278 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 4, 5] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1280 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 4, 5] 5
    ⟨1098888, 73323880, 1060031490,
    425201455, 3615090402, 5565624596,
    18312, -313167540, 5135495764,
    5928987358, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 4, 5] 5 (r1032 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 5] 5 (r902 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 4] 5 (r918 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 2, 4, 5] 4 (r1279 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 2, 4, 5] 3 (r1194 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 2, 4, 5] 2 (r1247 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 2, 4, 5] 1 (r1274 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 2, 4, 5] 0 (r1278 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 4, 5] 5) t
  exact u

private theorem r1281 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 4, 6] 3
    ⟨240, 65515, 2551220,
    1139250, 31551450, 28253904,
    92598240, -513240, 85867320,
    44677332, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 4, 6] 3 (r922 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 2, 4, 6] 2 (r1196 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 2, 4, 6] 1 (r1249 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 2, 4, 6] 0 (r1275 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 4, 6] 3) t
  exact u

private theorem r1282 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 4, 6] 4
    ⟨6797, 897092, 24639916,
    9388134, 239856498, 188402536,
    598607688, -5677980, 477926036,
    259489202, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 4, 6] 4 (r1034 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 6] 4 (r904 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 5] 4 (r920 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 2, 4, 6] 3 (r1281 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 2, 4, 6] 2 (r1196 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 2, 4, 6] 1 (r1249 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 2, 4, 6] 0 (r1275 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 4, 6] 4) t
  exact u

private theorem r1283 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 4, 7] 2
    ⟨0, 315, 33006,
    13461, 970200, 621754,
    7461650, -3990, 4083450,
    1378860, 7527100⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 4, 7] 2 (r924 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 2, 4, 7] 1 (r1198 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 2, 4, 7] 0 (r1250 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 4, 7] 2) t
  exact u

private theorem r1284 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 4, 7] 3
    ⟨21, 6966, 382110,
    136329, 7861980, 4418696,
    48537790, -65940, 22756860,
    7894746, 44060450⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 4, 7] 3 (r1036 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 7] 3 (r906 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 6] 3 (r922 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 2, 4, 7] 2 (r1283 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 2, 4, 7] 1 (r1198 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 2, 4, 7] 0 (r1250 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 4, 7] 3) t
  exact u

private theorem r1285 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 4, 8] 1
    ⟨0, 0, 224,
    84, 18130, 9576,
    305340, 0, 132720,
    33180, 736680⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 4, 8] 1 (r926 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 2, 4, 8] 0 (r1199 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 4, 8] 1) t
  exact u

private theorem r1286 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 4, 8] 2
    ⟨0, 28, 3907,
    1316, 165480, 76629,
    2009000, -420, 739900,
    187390, 4260340⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 4, 8] 2 (r1038 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 8] 2 (r908 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 7] 2 (r924 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 2, 4, 8] 1 (r1285 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 2, 4, 8] 0 (r1199 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 4, 8] 2) t
  exact u

private theorem r1287 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 4, 9] 0
    ⟨0, 0, 0,
    0, 195, 91,
    8385, 0, 3315,
    663, 37440⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 4, 9] 0 (r927 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 4, 9] 0) t
  exact u

private theorem r1288 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 4, 9] 1
    ⟨0, 0, 22,
    7, 2380, 980,
    56280, 0, 18480,
    3696, 213780⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 4, 9] 1 (r1040 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 9] 1 (r910 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 8] 1 (r926 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 2, 4, 9] 0 (r1287 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 4, 9] 1) t
  exact u

private theorem r1289 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 4, 10] 0
    ⟨0, 0, 0,
    0, 21, 8,
    1190, 0, 378,
    63, 7420⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 4, 10] 0 (r1042 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 10] 0 (r911 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 9] 0 (r927 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 4, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1290 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 4] 9
    ⟨4781557183536, 29907792140688, 359196013718514,
    -191217436640559, -8305945169466, -491611633837520,
    1308368584180, 59378256166320, -11599004468268,
    106318621177902, -60954179020⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 4] 9 (r929 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 0, 0, 2, 4] 8 (r1201 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 0, 0, 2, 4] 7 (r1252 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 0, 0, 2, 4] 6 (r1277 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 0, 0, 2, 4] 5 (r1280 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 0, 0, 2, 4] 4 (r1282 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 0, 0, 2, 4] 3 (r1284 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 0, 0, 2, 4] 2 (r1286 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 0, 0, 2, 4] 1 (r1288 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 0, 0, 2, 4] 0 (r1289 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 4] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1291 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 4] 10
    ⟨52775405155704, 198995080081140, 3108413408689820,
    -1770731522667100, -108461681782468, -4341149883966084,
    18510194294858, 614327163828840, -117178120387972,
    997269241915604, -988633820510⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 4] 10 (r1045 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 3] 10 (r913 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 0, 0, 2, 4] 9 (r1290 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 0, 0, 2, 4] 8 (r1201 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 0, 0, 2, 4] 7 (r1252 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 0, 0, 2, 4] 6 (r1277 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 0, 0, 2, 4] 5 (r1280 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 0, 0, 2, 4] 4 (r1282 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 0, 0, 2, 4] 3 (r1284 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 0, 0, 2, 4] 2 (r1286 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 0, 0, 2, 4] 1 (r1288 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 0, 0, 2, 4] 0 (r1289 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 4] 10) t
  exact u

private theorem r1292 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 5, 5] 3
    ⟨320, 86532, 2812096,
    1726620, 19281500, 42990864,
    0, -769860, 87633504,
    89289144, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 5, 5] 3 (r931 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 2, 5, 5] 2 (r1203 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 2, 5, 5] 1 (r1254 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 2, 5, 5] 0 (r1278 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 5, 5] 3) t
  exact u

private theorem r1293 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 5, 5] 4
    ⟨9002, 1174712, 26764864,
    14431704, 143737524, 290941308,
    0, -8534736, 498107484,
    517488804, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 5, 5] 4 (r1048 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 5] 4 (r920 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 4] 4 (r920 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 2, 5, 5] 3 (r1292 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 2, 5, 5] 2 (r1203 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 2, 5, 5] 1 (r1254 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 2, 5, 5] 0 (r1278 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 5, 5] 4) t
  exact u

private theorem r1294 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 5, 6] 2
    ⟨0, 525, 43890,
    27020, 753200, 1251474,
    2170434, -7980, 5485326,
    4136580, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 5, 6] 2 (r933 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 2, 5, 6] 1 (r1205 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 2, 5, 6] 0 (r1255 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 5, 6] 2) t
  exact u

private theorem r1295 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 5, 6] 3
    ⟨35, 11452, 496972,
    276647, 5944470, 9008132,
    13788852, -131880, 31032064,
    23663458, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 5, 6] 3 (r1050 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 6] 3 (r922 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 5] 3 (r931 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 2, 5, 6] 2 (r1294 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 2, 5, 6] 1 (r1205 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 2, 5, 6] 0 (r1255 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 5, 6] 3) t
  exact u

private theorem r1296 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 5, 7] 1
    ⟨0, 0, 364,
    210, 19208, 23940,
    183204, 0, 232260,
    132720, 173880⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 5, 7] 1 (r935 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 2, 5, 7] 0 (r1206 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 5, 7] 1) t
  exact u

private theorem r1297 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 5, 7] 2
    ⟨0, 56, 6182,
    3304, 169938, 192954,
    1168454, -1050, 1304458,
    749560, 1001980⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 5, 7] 2 (r1052 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 7] 2 (r924 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 6] 2 (r933 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 2, 5, 7] 1 (r1296 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 2, 5, 7] 0 (r1206 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 5, 7] 2) t
  exact u

private theorem r1298 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 5, 8] 0
    ⟨0, 0, 0,
    0, 273, 273,
    7878, 0, 7293,
    3315, 17628⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 5, 8] 0 (r936 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 5, 8] 0) t
  exact u

private theorem r1299 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 5, 8] 1
    ⟨0, 0, 42,
    21, 3213, 2940,
    50652, 0, 40656,
    18480, 100296⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 5, 8] 1 (r1054 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 8] 1 (r926 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 7] 1 (r935 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 2, 5, 8] 0 (r1298 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 5, 8] 1) t
  exact u

private theorem r1300 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 5, 9] 0
    ⟨0, 0, 0,
    0, 36, 28,
    1491, 0, 1008,
    378, 5208⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 5, 9] 0 (r1056 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 9] 0 (r927 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 8] 0 (r936 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 5, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1301 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 5] 8
    ⟨52997704592, 1040933541536, 17828650212156,
    -4730469688798, 64545762397452, -27917439083996,
    12708333246, 1352982505140, -33928184347092,
    5726481183528, -438116112⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 5] 8 (r938 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 0, 0, 2, 5] 7 (r1208 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 0, 0, 2, 5] 6 (r1257 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 0, 0, 2, 5] 5 (r1280 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 0, 0, 2, 5] 4 (r1293 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 0, 0, 2, 5] 3 (r1295 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 0, 0, 2, 5] 2 (r1297 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 0, 0, 2, 5] 1 (r1299 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 0, 0, 2, 5] 0 (r1300 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 5] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1302 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 5] 9
    ⟨626910280248, 9174974200560, 155094231566484,
    -47788898606316, 502294805679576, -253827351346968,
    198858236584, 15132421415160, -283339005300848,
    55446864775372, -8394713404⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 5] 9 (r1059 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 4] 9 (r929 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 0, 0, 2, 5] 8 (r1301 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 0, 0, 2, 5] 7 (r1208 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 0, 0, 2, 5] 6 (r1257 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 0, 0, 2, 5] 5 (r1280 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 0, 0, 2, 5] 4 (r1293 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 0, 0, 2, 5] 3 (r1295 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 0, 0, 2, 5] 2 (r1297 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 0, 0, 2, 5] 1 (r1299 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 0, 0, 2, 5] 0 (r1300 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 5] 9) t
  exact u

private theorem r1303 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 6, 6] 1
    ⟨0, 0, 420,
    280, 17164, 31920,
    85848, 0, 265440,
    199080, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 6, 6] 1 (r940 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 2, 6, 6] 0 (r1209 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 6, 6] 1) t
  exact u

private theorem r1304 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 6, 6] 2
    ⟨0, 70, 7070,
    4410, 149604, 257712,
    536088, -1400, 1493856,
    1124340, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 6, 6] 2 (r1061 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 6] 2 (r933 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 6, 5] 2 (r933 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 2, 6, 6] 1 (r1303 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 2, 6, 6] 0 (r1209 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 6, 6] 2) t
  exact u

private theorem r1305 : Row P [0, 0, 0, 0, 0, 0, 1, 2, 6, 7] 0
    ⟨0, 0, 0,
    0, 273, 455,
    4537, 0, 9945,
    6630, 3380⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 2, 6, 7] 0 (r941 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 2, 6, 7] 0) t
  exact u

private theorem r1306 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 6, 7] 1
    ⟨0, 0, 56,
    35, 3144, 4900,
    28292, 0, 55440,
    36960, 19180⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 6, 7] 1 (r1063 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 7] 1 (r935 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 6, 6] 1 (r940 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 2, 6, 7] 0 (r1305 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 6, 7] 1) t
  exact u

private theorem r1307 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 6, 8] 0
    ⟨0, 0, 0,
    0, 42, 56,
    1147, 0, 1638,
    945, 1988⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 6, 8] 0 (r1065 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 8] 0 (r936 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 6, 7] 0 (r941 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 6, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1308 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 6] 7
    ⟨419911723, 17062984820, 456202713540,
    -69678554680, 3953909407518, -744704371796,
    8830723823558, 18790366140, -2072314451928,
    151117828680, -1986068⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 6] 7 (r943 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 0, 2, 6] 6 (r1211 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 0, 2, 6] 5 (r1259 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 0, 2, 6] 4 (r1282 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 0, 2, 6] 3 (r1295 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 0, 2, 6] 2 (r1304 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 0, 2, 6] 1 (r1306 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 0, 2, 6] 0 (r1307 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 6] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1309 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 6] 8
    ⟨5505926552, 168530220936, 4102315229600,
    -766749675580, 31329132540342, -7097730915324,
    63392095411274, 231695096640, -17705966667312,
    1540989987684, -49963452⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 6] 8 (r1068 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 5] 8 (r938 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 0, 2, 6] 7 (r1308 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 0, 2, 6] 6 (r1211 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 0, 2, 6] 5 (r1259 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 0, 2, 6] 4 (r1282 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 0, 2, 6] 3 (r1295 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 0, 2, 6] 2 (r1304 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 0, 2, 6] 1 (r1306 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 0, 2, 6] 0 (r1307 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 6] 8) t
  exact u

private theorem r1310 : Row P [0, 0, 0, 0, 0, 0, 0, 2, 7, 7] 0
    ⟨0, 0, 0,
    0, 42, 70,
    842, 0, 1890,
    1260, 640⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 1, 7, 7] 0 (r1070 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 6, 7] 0 (r941 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 7, 6] 0 (r941 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 2, 7, 7] 0) t
  exact u

private theorem r1311 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 7] 6
    ⟨2364960, 181271940, 7615563990,
    -695064525, 121039475802, -12554072510,
    641757270842, 172996110, -62876362410,
    2523561660, 640713836140⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 7] 6 (r945 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 0, 2, 7] 5 (r1213 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 0, 2, 7] 4 (r1261 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 0, 2, 7] 3 (r1284 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 0, 2, 7] 2 (r1297 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 0, 2, 7] 1 (r1306 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 0, 2, 7] 0 (r1310 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 7] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1312 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 7] 7
    ⟨36294734, 2008683306, 72132885412,
    -8558289026, 983332405986, -127877951082,
    4625536021723, 2462093550, -556994650744,
    27791163260, 4205109270191⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 7] 7 (r1073 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 6] 7 (r943 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 0, 2, 7] 6 (r1311 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 0, 2, 7] 5 (r1213 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 0, 2, 7] 4 (r1261 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 0, 2, 7] 3 (r1284 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 0, 2, 7] 2 (r1297 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 0, 2, 7] 1 (r1306 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 0, 2, 7] 0 (r1310 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 7] 7) t
  exact u

private theorem r1313 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 8] 5
    ⟨8818, 1324830, 90472290,
    -4779675, 2440341813, -146618486,
    23721458558, 1025640, -1233059268,
    28688730, 56405318032⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 8] 5 (r947 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 0, 2, 8] 4 (r1215 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 0, 2, 8] 3 (r1263 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 0, 2, 8] 2 (r1286 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 0, 2, 8] 1 (r1299 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 0, 2, 8] 0 (r1307 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 8] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1314 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 8] 6
    ⟨175871, 17157255, 926544233,
    -69589129, 20572520934, -1648461633,
    172401730607, 18539955, -11552931146,
    356359840, 365705553979⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 8] 6 (r1075 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 7] 6 (r945 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 0, 2, 8] 5 (r1313 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 0, 2, 8] 4 (r1215 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 0, 2, 8] 3 (r1263 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 0, 2, 8] 2 (r1286 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 0, 2, 8] 1 (r1299 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 0, 2, 8] 0 (r1307 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 8] 6) t
  exact u

private theorem r1315 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 9] 4
    ⟨17, 6372, 778866,
    -21081, 35712096, -1193780,
    590106426, 3150, -16942212,
    216468, 2578844688⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 9] 4 (r949 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 0, 2, 9] 3 (r1217 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 0, 2, 9] 2 (r1265 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 0, 2, 9] 1 (r1288 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 0, 2, 9] 0 (r1300 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 9] 4) t
  exact u

private theorem r1316 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 9] 5
    ⟨578, 106130, 9021660,
    -407260, 318742873, -15731926,
    4354802506, 93660, -174019608,
    3315396, 16505586552⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 9] 5 (r1077 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 8] 5 (r947 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 0, 2, 9] 4 (r1315 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 0, 2, 9] 3 (r1217 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 0, 2, 9] 2 (r1265 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 0, 2, 9] 1 (r1288 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 0, 2, 9] 0 (r1300 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 9] 5) t
  exact u

private theorem r1317 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 10] 3
    ⟨0, 16, 4613,
    -45, 389760, -6188,
    10972360, 0, -161028,
    882, 81625880⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 10] 3 (r951 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 0, 2, 10] 2 (r1219 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 0, 2, 10] 1 (r1267 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 0, 2, 10] 0 (r1289 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 10] 3) t
  exact u

private theorem r1318 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 10] 4
    ⟨1, 446, 66252,
    -1573, 3821103, -109068,
    83224064, 252, -1957192,
    21308, 515383624⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 10] 4 (r1079 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 9] 4 (r949 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 0, 2, 10] 3 (r1317 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 0, 2, 10] 2 (r1219 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 0, 2, 10] 1 (r1267 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 0, 2, 10] 0 (r1289 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 10] 4) t
  exact u

private theorem r1319 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 11] 2
    ⟨0, 0, 15,
    0, 3052, -14,
    158774, 0, -882,
    0, 2011660⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 11] 2 (r953 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 0, 2, 11] 1 (r1221 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 0, 2, 11] 0 (r1268 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 11] 2) t
  exact u

private theorem r1320 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 11] 3
    ⟨0, 1, 344,
    -3, 35560, -495,
    1267042, 0, -15848,
    76, 12521810⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 11] 3 (r1081 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 10] 3 (r951 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 0, 2, 11] 2 (r1319 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 0, 2, 11] 1 (r1221 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 0, 2, 11] 0 (r1268 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 11] 3) t
  exact u

private theorem r1321 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 12] 1
    ⟨0, 0, 0,
    0, 14, 0,
    1764, 0, 0,
    0, 41160⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 12] 1 (r955 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 0, 2, 12] 0 (r1222 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 12] 1) t
  exact u

private theorem r1322 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 12] 2
    ⟨0, 0, 1,
    0, 244, -1,
    15624, 0, -76,
    0, 252420⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 12] 2 (r1083 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 11] 2 (r953 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 0, 2, 12] 1 (r1321 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 0, 2, 12] 0 (r1222 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 12] 2) t
  exact u

private theorem r1323 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 2, 13] 0
    ⟨0, 0, 0,
    0, 0, 0,
    13, 0, 0,
    0, 728⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 2, 13] 0 (r956 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 2, 13] 0) t
  exact u

private theorem r1324 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 13] 1
    ⟨0, 0, 0,
    0, 1, 0,
    152, 0, 0,
    0, 4396⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 13] 1 (r1085 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 12] 1 (r955 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 0, 2, 13] 0 (r1323 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 13] 1) t
  exact u

private theorem r1325 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 2, 14] 0
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 68⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 1, 14] 0 (r1087 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 13] 0 (r956 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 2, 14] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1326 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 2] 13
    ⟨2386325776441783176, -22222267948204416092, 18206313929679233176,
    39235424170580826188, -7907802977739563262, -30535831506143585076,
    1722654923379454364, -7128635484910539600, 4136058338614828080,
    2811368659634895360, -145217505586054808⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 2] 13 (r958 P)
    (prepend_row 13 [2, 0, 0, 0, 0, 0, 0, 0, 0, 2] 12 (r1224 P)
    (prepend_row (-78) [3, 0, 0, 0, 0, 0, 0, 0, 0, 2] 11 (r1270 P)
    (prepend_row 286 [4, 0, 0, 0, 0, 0, 0, 0, 0, 2] 10 (r1291 P)
    (prepend_row (-715) [5, 0, 0, 0, 0, 0, 0, 0, 0, 2] 9 (r1302 P)
    (prepend_row 1287 [6, 0, 0, 0, 0, 0, 0, 0, 0, 2] 8 (r1309 P)
    (prepend_row (-1716) [7, 0, 0, 0, 0, 0, 0, 0, 0, 2] 7 (r1312 P)
    (prepend_row 1716 [8, 0, 0, 0, 0, 0, 0, 0, 0, 2] 6 (r1314 P)
    (prepend_row (-1287) [9, 0, 0, 0, 0, 0, 0, 0, 0, 2] 5 (r1316 P)
    (prepend_row 715 [10, 0, 0, 0, 0, 0, 0, 0, 0, 2] 4 (r1318 P)
    (prepend_row (-286) [11, 0, 0, 0, 0, 0, 0, 0, 0, 2] 3 (r1320 P)
    (prepend_row 78 [12, 0, 0, 0, 0, 0, 0, 0, 0, 2] 2 (r1322 P)
    (prepend_row (-13) [13, 0, 0, 0, 0, 0, 0, 0, 0, 2] 1 (r1324 P)
    (prepend_row 1 [14, 0, 0, 0, 0, 0, 0, 0, 0, 2] 0 (r1325 P)
    (done_row P)))))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 2] 13) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1327 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 2] 14
    ⟨25446901863388831826, -245765954968806982346, 207181669311841236194,
    453007032459519282654, -92715760501248498964, -364979684290873252874,
    20882922453149623994, -86832092135572725942, 51347774931156800460,
    34998582105155181240, -1830648362733707226⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 1] 14 (r1090 P)
    (prepend_row 14 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2] 13 (r1326 P)
    (prepend_row (-91) [2, 0, 0, 0, 0, 0, 0, 0, 0, 2] 12 (r1224 P)
    (prepend_row 364 [3, 0, 0, 0, 0, 0, 0, 0, 0, 2] 11 (r1270 P)
    (prepend_row (-1001) [4, 0, 0, 0, 0, 0, 0, 0, 0, 2] 10 (r1291 P)
    (prepend_row 2002 [5, 0, 0, 0, 0, 0, 0, 0, 0, 2] 9 (r1302 P)
    (prepend_row (-3003) [6, 0, 0, 0, 0, 0, 0, 0, 0, 2] 8 (r1309 P)
    (prepend_row 3432 [7, 0, 0, 0, 0, 0, 0, 0, 0, 2] 7 (r1312 P)
    (prepend_row (-3003) [8, 0, 0, 0, 0, 0, 0, 0, 0, 2] 6 (r1314 P)
    (prepend_row 2002 [9, 0, 0, 0, 0, 0, 0, 0, 0, 2] 5 (r1316 P)
    (prepend_row (-1001) [10, 0, 0, 0, 0, 0, 0, 0, 0, 2] 4 (r1318 P)
    (prepend_row 364 [11, 0, 0, 0, 0, 0, 0, 0, 0, 2] 3 (r1320 P)
    (prepend_row (-91) [12, 0, 0, 0, 0, 0, 0, 0, 0, 2] 2 (r1322 P)
    (prepend_row 14 [13, 0, 0, 0, 0, 0, 0, 0, 0, 2] 1 (r1324 P)
    (prepend_row (-1) [14, 0, 0, 0, 0, 0, 0, 0, 0, 2] 0 (r1325 P)
    (done_row P))))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 2] 14) t
  exact u

private theorem r1328 : Row P [0, 0, 0, 0, 1, 3, 3, 3, 3, 3] 0
    ⟨0, 1560, 0,
    40560, 0, 0,
    0, 50960, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 3, 3, 3, 3, 3] 0 (r959 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 3, 3, 3, 3, 3] 0) t
  exact u

private theorem r1329 : Row P [0, 0, 0, 0, 0, 3, 3, 3, 3, 3] 1
    ⟨120, 18600, 0,
    256200, 0, 0,
    0, 228200, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 3, 3] 1 (r880 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 3, 3, 3] 1 (r880 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 2, 3, 3] 1 (r880 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 2, 3] 1 (r880 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 3, 2] 1 (r880 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 3, 3, 3, 3, 3] 0 (r1328 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 3, 3, 3] 1) t
  exact u

private theorem r1330 : Row P [0, 0, 0, 0, 0, 3, 3, 3, 3, 4] 0
    ⟨0, 360, 2160,
    10740, 0, 25440,
    0, 15380, 0,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 2, 3, 3, 3, 4] 0 (r881 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 2, 3, 3, 4] 0 (r881 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 2, 3, 4] 0 (r881 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 2, 4] 0 (r881 P)
    (prepend_row 1 [0, 0, 0, 0, 3, 3, 3, 3, 3] 0 (r959 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 3, 3, 3, 3, 4] 0) t
  exact u

private theorem r1331 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 3, 3] 3
    ⟨105960, 6913320, 30240,
    52085040, 0, 356160,
    0, 27605200, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 3, 3, 3, 3] 3 (r961 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 3, 3, 3, 3] 2 (r1226 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 3, 3, 3, 3] 1 (r1329 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 3, 3, 3, 3] 0 (r1330 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 3, 3] 3) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1332 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 3, 3] 4
    ⟨1518480, 62037960, 1008000,
    317342088, -82320, 8329440,
    0, 112345072, -191520,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 3] 4 (r883 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 3, 3] 4 (r883 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 2, 3] 4 (r883 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3, 2] 4 (r883 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 3, 3, 3, 3] 3 (r1331 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 3, 3, 3, 3] 2 (r1226 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 3, 3, 3, 3] 1 (r1329 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 3, 3, 3, 3] 0 (r1330 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 3, 3] 4) t
  exact u

private theorem r1333 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 3, 4] 2
    ⟨900, 156510, 813960,
    2375940, 0, 6271440,
    0, 2310980, 0,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 3, 3, 3, 4] 2 (r963 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 3, 3, 3, 4] 1 (r1228 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 3, 3, 3, 4] 0 (r1330 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 3, 4] 2) t
  exact u

private theorem r1334 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 3, 4] 3
    ⟨19830, 1660980, 6471780,
    15801030, 0, 35656320,
    0, 10572730, 0,
    47880, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 4] 3 (r885 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 3, 4] 3 (r885 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 2, 4] 3 (r885 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3, 3] 3 (r961 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 3, 3, 3, 4] 2 (r1333 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 3, 3, 3, 4] 1 (r1228 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 3, 3, 3, 4] 0 (r1330 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 3, 4] 3) t
  exact u

private theorem r1335 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 3, 5] 1
    ⟨0, 1680, 39480,
    61782, 288120, 487200,
    0, 104538, 670320,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 3, 3, 3, 5] 1 (r965 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 3, 3, 3, 5] 0 (r1229 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 3, 5] 1) t
  exact u

private theorem r1336 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 3, 5] 2
    ⟨120, 25866, 352800,
    457254, 1954260, 2846760,
    0, 502348, 3424680,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 5] 2 (r887 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 3, 5] 2 (r887 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 2, 5] 2 (r887 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3, 4] 2 (r963 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 3, 3, 3, 5] 1 (r1335 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 3, 3, 3, 5] 0 (r1229 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 3, 5] 2) t
  exact u

private theorem r1337 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 3, 6] 0
    ⟨0, 0, 780,
    975, 18720, 18720,
    63960, 3211, 63960,
    0, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 3, 3, 3, 6] 0 (r966 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 3, 6] 0) t
  exact u

private theorem r1338 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 3, 6] 1
    ⟨0, 210, 8820,
    8652, 134400, 113820,
    375900, 15988, 328020,
    0, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 6] 1 (r889 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 3, 6] 1 (r889 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 2, 6] 1 (r889 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3, 5] 1 (r965 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 3, 3, 3, 6] 0 (r1337 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 3, 6] 1) t
  exact u

private theorem r1339 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 3, 7] 0
    ⟨0, 0, 120,
    108, 4500, 3000,
    32160, 382, 16080,
    0, 31800⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 3, 7] 0 (r890 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 3, 7] 0 (r890 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 2, 7] 0 (r890 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3, 6] 0 (r966 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 3, 7] 0) t
  exact u

private theorem r1340 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 3, 3] 6
    ⟨1006274520, 20618370660, 2129331120,
    35474251428, -458224200, 11541873000,
    33380760, -9317672168, -795499320,
    7182000, -445200⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 3, 3] 6 (r968 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 3, 3, 3] 5 (r1231 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 3, 3, 3] 4 (r1332 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 3, 3, 3] 3 (r1334 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 3, 3, 3] 2 (r1336 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 3, 3, 3] 1 (r1338 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 3, 3, 3] 0 (r1339 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 3, 3] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1341 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3, 3] 7
    ⟨11547282180, 166172761944, 30750781740,
    133943324886, -7799903160, 124398376200,
    758392320, -97614981653, -10502829960,
    290251500, -18327120⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 3] 7 (r892 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2, 3] 7 (r892 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 2] 7 (r892 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 3, 3, 3] 6 (r1340 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 3, 3, 3] 5 (r1231 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 3, 3, 3] 4 (r1332 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 3, 3, 3] 3 (r1334 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 3, 3, 3] 2 (r1336 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 3, 3, 3] 1 (r1338 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 3, 3, 3] 0 (r1339 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3, 3] 7) t
  exact u

private theorem r1342 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 4, 4] 1
    ⟨0, 2520, 36680,
    96740, 0, 577920,
    0, 174300, 0,
    223440, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 3, 3, 4, 4] 1 (r970 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 3, 3, 4, 4] 0 (r1232 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 4, 4] 1) t
  exact u

private theorem r1343 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 4, 4] 2
    ⟨180, 37560, 312760,
    701890, 0, 3346560,
    0, 844130, 0,
    1157520, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 4] 2 (r894 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 4, 4] 2 (r894 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3, 4] 2 (r963 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 4, 3] 2 (r963 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 3, 3, 4, 4] 1 (r1342 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 3, 3, 4, 4] 0 (r1232 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 4, 4] 2) t
  exact u

private theorem r1344 : Row P [0, 0, 0, 0, 0, 1, 3, 3, 4, 5] 0
    ⟨0, 0, 1040,
    2210, 8190, 31876,
    0, 7683, 34580,
    21320, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 3, 3, 4, 5] 0 (r971 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 3, 4, 5] 0) t
  exact u

private theorem r1345 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 4, 5] 1
    ⟨0, 420, 10822,
    18725, 56140, 189784,
    0, 38220, 176960,
    109340, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 5] 1 (r896 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 4, 5] 1 (r896 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3, 5] 1 (r965 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 4, 4] 1 (r970 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 3, 3, 4, 5] 0 (r1344 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 4, 5] 1) t
  exact u

private theorem r1346 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 4, 6] 0
    ⟨0, 0, 210,
    315, 3930, 6766,
    11970, 1198, 17330,
    5360, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 4, 6] 0 (r897 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 4, 6] 0 (r897 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 3, 6] 0 (r966 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 4, 5] 0 (r971 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 4, 6] 0) t
  exact u

private theorem r1347 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 3, 4] 5
    ⟨14367180, 631337100, 2798305090,
    2742847135, -4155480, 7965827324,
    167580, 220701572, -13029380,
    177556540, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 3, 4] 5 (r973 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 3, 3, 4] 4 (r1234 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 3, 3, 4] 3 (r1334 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 3, 3, 4] 2 (r1343 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 3, 3, 4] 1 (r1345 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 3, 3, 4] 0 (r1346 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 3, 4] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1348 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3, 4] 6
    ⟨186258660, 5702232760, 22720602968,
    16049152560, -91035420, 46696567356,
    6411020, -1858690520, -222606860,
    2056426120, -77000⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 4] 6 (r899 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2, 4] 6 (r899 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 3] 6 (r968 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 3, 3, 4] 5 (r1347 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 3, 3, 4] 4 (r1234 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 3, 3, 4] 3 (r1334 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 3, 3, 4] 2 (r1343 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 3, 3, 4] 1 (r1345 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 3, 3, 4] 0 (r1346 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3, 4] 6) t
  exact u

private theorem r1349 : Row P [0, 0, 0, 0, 0, 0, 3, 3, 5, 5] 0
    ⟨0, 0, 240,
    440, 2444, 8888,
    0, 1722, 13864,
    10720, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 3, 5, 5] 0 (r900 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 2, 5, 5] 0 (r900 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 4, 5] 0 (r971 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 5, 4] 0 (r971 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 3, 5, 5] 0) t
  exact u

private theorem r1350 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 3, 5] 4
    ⟨118904, 11074744, 146552840,
    89776484, 730444904, 618764048,
    0, 31803996, 774588304,
    6410320, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 3, 5] 4 (r975 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 3, 3, 5] 3 (r1236 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 3, 3, 5] 2 (r1336 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 3, 3, 5] 1 (r1345 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 3, 3, 5] 0 (r1349 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 3, 5] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1351 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3, 5] 5
    ⟨1925952, 114309440, 1249569790,
    600038565, 5263645884, 3675425712,
    25368, 69247780, 4098226776,
    91726740, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 5] 5 (r902 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2, 5] 5 (r902 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 4] 5 (r973 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 3, 3, 5] 4 (r1350 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 3, 3, 5] 3 (r1236 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 3, 3, 5] 2 (r1336 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 3, 3, 5] 1 (r1345 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 3, 3, 5] 0 (r1349 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3, 5] 5) t
  exact u

private theorem r1352 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 3, 6] 3
    ⟨480, 116470, 3633560,
    1795710, 47370540, 24245144,
    129008880, 1393952, 73379320,
    75040, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 3, 6] 3 (r977 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 3, 3, 6] 2 (r1238 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 3, 3, 6] 1 (r1338 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 3, 3, 6] 0 (r1346 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 3, 6] 3) t
  exact u

private theorem r1353 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3, 6] 4
    ⟨12544, 1480584, 33796210,
    13515019, 352474836, 149389968,
    832028232, 5275844, 394378824,
    1698060, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 6] 4 (r904 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2, 6] 4 (r904 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 5] 4 (r975 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 3, 3, 6] 3 (r1352 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 3, 3, 6] 2 (r1238 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 3, 3, 6] 1 (r1338 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 3, 3, 6] 0 (r1346 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3, 6] 4) t
  exact u

private theorem r1354 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 3, 7] 2
    ⟨0, 630, 52920,
    23598, 1501500, 621600,
    10339560, 38752, 3529680,
    0, 10600800⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 3, 7] 2 (r979 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 3, 3, 7] 1 (r1240 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 3, 3, 7] 0 (r1339 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 3, 7] 2) t
  exact u

private theorem r1355 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3, 7] 3
    ⟨42, 12392, 574042,
    209427, 11743620, 4018464,
    67141480, 175022, 19186160,
    13580, 61867400⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 7] 3 (r906 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2, 7] 3 (r906 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 6] 3 (r977 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 3, 3, 7] 2 (r1354 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 3, 3, 7] 1 (r1240 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 3, 3, 7] 0 (r1339 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3, 7] 3) t
  exact u

private theorem r1356 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 3, 8] 1
    ⟨0, 0, 420,
    182, 29960, 11480,
    420280, 798, 115080,
    0, 1035440⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 3, 8] 1 (r981 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 3, 3, 8] 0 (r1241 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 3, 8] 1) t
  exact u

private theorem r1357 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3, 8] 2
    ⟨0, 56, 6440,
    2269, 254940, 79380,
    2763180, 3983, 631260,
    0, 5970720⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 8] 2 (r908 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2, 8] 2 (r908 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 7] 2 (r979 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 3, 3, 8] 1 (r1356 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 3, 3, 8] 0 (r1241 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3, 8] 2) t
  exact u

private theorem r1358 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 3, 9] 0
    ⟨0, 0, 0,
    0, 390, 156,
    11440, 13, 2860,
    0, 52520⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 3, 9] 0 (r982 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 3, 9] 0) t
  exact u

private theorem r1359 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3, 9] 1
    ⟨0, 0, 42,
    15, 3920, 1204,
    76860, 70, 15820,
    0, 299040⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 9] 1 (r910 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2, 9] 1 (r910 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 8] 1 (r981 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 3, 3, 9] 0 (r1358 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3, 9] 1) t
  exact u

private theorem r1360 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 3, 10] 0
    ⟨0, 0, 0,
    0, 42, 14,
    1610, 1, 322,
    0, 10360⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 3, 10] 0 (r911 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 2, 10] 0 (r911 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 9] 0 (r982 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 3, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1361 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 3] 9
    ⟨7795346381928, 31408467863136, 35598669267630,
    -114615210264219, -12085635730812, 68583956877016,
    1818977896120, -19374569881240, -9292031601832,
    1473070271400, -85594578160⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 3] 9 (r984 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 0, 0, 3, 3] 8 (r1243 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 0, 0, 3, 3] 7 (r1341 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 0, 0, 3, 3] 6 (r1348 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 0, 0, 3, 3] 5 (r1351 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 0, 0, 3, 3] 4 (r1353 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 0, 0, 3, 3] 3 (r1355 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 0, 0, 3, 3] 2 (r1357 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 0, 0, 3, 3] 1 (r1359 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 0, 0, 3, 3] 0 (r1360 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 3] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1362 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 3] 10
    ⟨84421101515856, 154202578969320, 431989458052880,
    -1110158032301290, -156184686121016, 577014649172864,
    25682653174752, -41439453482266, -88207684143208,
    23484574058400, -1384743819480⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 3] 10 (r913 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 2] 10 (r913 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 0, 0, 3, 3] 9 (r1361 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 0, 0, 3, 3] 8 (r1243 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 0, 0, 3, 3] 7 (r1341 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 0, 0, 3, 3] 6 (r1348 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 0, 0, 3, 3] 5 (r1351 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 0, 0, 3, 3] 4 (r1353 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 0, 0, 3, 3] 3 (r1355 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 0, 0, 3, 3] 2 (r1357 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 0, 0, 3, 3] 1 (r1359 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 0, 0, 3, 3] 0 (r1360 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 3] 10) t
  exact u

private theorem r1363 : Row P [0, 0, 0, 0, 0, 1, 3, 4, 4, 4] 0
    ⟨0, 0, 1170,
    3510, 0, 36270,
    0, 12090, 0,
    19890, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 3, 4, 4, 4] 0 (r985 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 3, 4, 4, 4] 0) t
  exact u

private theorem r1364 : Row P [0, 0, 0, 0, 0, 0, 3, 4, 4, 4] 1
    ⟨0, 630, 11340,
    28350, 0, 209790,
    0, 60060, 0,
    101430, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 4, 4] 1 (r915 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 4, 4] 1 (r970 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 3, 4] 1 (r970 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 4, 3] 1 (r970 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 3, 4, 4, 4] 0 (r1363 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 4, 4, 4] 1) t
  exact u

private theorem r1365 : Row P [0, 0, 0, 0, 0, 0, 3, 4, 4, 5] 0
    ⟨0, 0, 300,
    690, 1680, 10196,
    0, 2652, 7630,
    7396, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 2, 4, 4, 5] 0 (r916 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 3, 4, 5] 0 (r971 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 3, 5] 0 (r971 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 4, 4] 0 (r985 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 3, 4, 4, 5] 0) t
  exact u

private theorem r1366 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 4, 4] 4
    ⟨174990, 15757130, 127462300,
    151583670, -23520, 909287456,
    0, 79192302, -106820,
    443769256, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 4, 4] 4 (r987 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 3, 4, 4] 3 (r1245 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 3, 4, 4] 2 (r1343 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 3, 4, 4] 1 (r1364 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 3, 4, 4] 0 (r1365 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 4, 4] 4) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1367 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 4, 4] 5
    ⟨2791530, 159467350, 1057691460,
    1037067010, -858270, 5634441274,
    32550, 277834298, -3019030,
    2609186804, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 4] 5 (r918 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 4] 5 (r973 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 3] 5 (r973 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 3, 4, 4] 4 (r1366 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 3, 4, 4] 3 (r1245 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 3, 4, 4] 2 (r1343 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 3, 4, 4] 1 (r1364 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 3, 4, 4] 0 (r1365 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 4, 4] 5) t
  exact u

private theorem r1368 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 4, 5] 3
    ⟨960, 223868, 4300954,
    4279611, 19642980, 50344672,
    0, 4607148, 49700420,
    39132044, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 4, 5] 3 (r989 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 3, 4, 5] 2 (r1247 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 3, 4, 5] 1 (r1345 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 3, 4, 5] 0 (r1365 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 4, 5] 3) t
  exact u

private theorem r1369 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 4, 5] 4
    ⟨24423, 2755970, 38455830,
    32598965, 141759744, 319089204,
    0, 20444214, 276710280,
    225577632, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 5] 4 (r920 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 5] 4 (r975 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 4] 4 (r987 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 3, 4, 5] 3 (r1368 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 3, 4, 5] 2 (r1247 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 3, 4, 5] 1 (r1345 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 3, 4, 5] 0 (r1365 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 4, 5] 4) t
  exact u

private theorem r1370 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 4, 6] 2
    ⟨0, 1575, 86520,
    73500, 1294230, 1699516,
    3883320, 159628, 4671380,
    1802360, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 4, 6] 2 (r991 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 3, 4, 6] 1 (r1249 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 3, 4, 6] 0 (r1346 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 4, 6] 2) t
  exact u

private theorem r1371 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 4, 6] 3
    ⟨105, 29638, 892514,
    650181, 9725520, 11097772,
    24583650, 776048, 25956770,
    10238354, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 6] 3 (r922 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 6] 3 (r977 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 5] 3 (r989 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 3, 4, 6] 2 (r1370 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 3, 4, 6] 1 (r1249 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 3, 4, 6] 0 (r1346 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 4, 6] 3) t
  exact u

private theorem r1372 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 4, 7] 1
    ⟨0, 0, 924,
    714, 40950, 39746,
    325150, 3990, 225750,
    57540, 316400⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 4, 7] 1 (r993 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 3, 4, 7] 0 (r1250 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 4, 7] 1) t
  exact u

private theorem r1373 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 4, 7] 2
    ⟨0, 168, 13252,
    8716, 329280, 272004,
    2068220, 20530, 1251040,
    322420, 1815100⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 7] 2 (r924 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 7] 2 (r979 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 6] 2 (r991 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 3, 4, 7] 1 (r1372 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 3, 4, 7] 0 (r1250 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 4, 7] 2) t
  exact u

private theorem r1374 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 4, 8] 0
    ⟨0, 0, 0,
    0, 780, 676,
    13845, 78, 7475,
    1430, 31980⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 4, 8] 0 (r994 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 4, 8] 0) t
  exact u

private theorem r1375 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 4, 8] 1
    ⟨0, 0, 112,
    70, 7140, 5019,
    88900, 420, 41300,
    7910, 181160⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 8] 1 (r926 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 8] 1 (r981 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 7] 1 (r993 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 3, 4, 8] 0 (r1374 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 4, 8] 1) t
  exact u

private theorem r1376 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 4, 9] 0
    ⟨0, 0, 0,
    0, 105, 71,
    2590, 7, 1050,
    161, 9380⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 4, 9] 0 (r927 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 3, 9] 0 (r982 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 8] 0 (r994 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 4, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1377 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 4] 8
    ⟨125243926500, 1931821648792, 11524174902156,
    -2188455813446, -171963604890, 1401523773818,
    22663566940, -2705118718778, -330424128300,
    2510459829206, -793712920⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 4] 8 (r996 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 0, 0, 3, 4] 7 (r1252 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 0, 0, 3, 4] 6 (r1348 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 0, 0, 3, 4] 5 (r1367 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 0, 0, 3, 4] 4 (r1369 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 0, 0, 3, 4] 3 (r1371 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 0, 0, 3, 4] 2 (r1373 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 0, 0, 3, 4] 1 (r1375 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 0, 0, 3, 4] 0 (r1376 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 4] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1378 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 4] 9
    ⟨1434921157152, 15843818660040, 98843343380460,
    -31330094930820, -2390359661634, -12077691947160,
    353570611310, -17256589152796, -3633832498730,
    24227750893724, -15150093140⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 4] 9 (r929 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 3] 9 (r984 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 0, 0, 3, 4] 8 (r1377 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 0, 0, 3, 4] 7 (r1252 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 0, 0, 3, 4] 6 (r1348 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 0, 0, 3, 4] 5 (r1367 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 0, 0, 3, 4] 4 (r1369 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 0, 0, 3, 4] 3 (r1371 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 0, 0, 3, 4] 2 (r1373 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 0, 0, 3, 4] 1 (r1375 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 0, 0, 3, 4] 0 (r1376 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 4] 9) t
  exact u

private theorem r1379 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 5, 5] 2
    ⟨0, 2100, 96600,
    104720, 798644, 2357768,
    0, 240492, 4112584,
    3604720, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 5, 5] 2 (r998 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 3, 5, 5] 1 (r1254 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 3, 5, 5] 0 (r1349 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 5, 5] 2) t
  exact u

private theorem r1380 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 5, 5] 3
    ⟨140, 39088, 978208,
    927080, 5861436, 15467172,
    0, 1181292, 23063040,
    20461308, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 5] 3 (r931 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 5] 3 (r989 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 4] 3 (r989 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 3, 5, 5] 2 (r1379 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 3, 5, 5] 1 (r1254 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 3, 5, 5] 0 (r1349 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 5, 5] 3) t
  exact u

private theorem r1381 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 5, 6] 1
    ⟨0, 0, 1260,
    1330, 32410, 71526,
    93786, 7980, 260274,
    172620, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 5, 6] 1 (r1000 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 3, 5, 6] 0 (r1255 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 5, 6] 1) t
  exact u

private theorem r1382 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 5, 6] 2
    ⟨0, 280, 17528,
    16191, 251664, 490476,
    583212, 41300, 1449924,
    967260, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 6] 2 (r933 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 6] 2 (r991 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 5] 2 (r998 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 3, 5, 6] 1 (r1381 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 3, 5, 6] 0 (r1255 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 5, 6] 2) t
  exact u

private theorem r1383 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 5, 7] 0
    ⟨0, 0, 0,
    0, 858, 1508,
    8216, 195, 11336,
    5720, 7540⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 5, 7] 0 (r1001 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 5, 7] 0) t
  exact u

private theorem r1384 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 5, 7] 1
    ⟨0, 0, 182,
    161, 7470, 11166,
    51226, 1050, 62642,
    31640, 42560⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 7] 1 (r935 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 7] 1 (r993 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 6] 1 (r1000 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 3, 5, 7] 0 (r1383 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 5, 7] 1) t
  exact u

private theorem r1385 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 5, 8] 0
    ⟨0, 0, 0,
    0, 147, 189,
    2303, 21, 2008,
    805, 4396⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 5, 8] 0 (r936 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 8] 0 (r994 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 7] 0 (r1001 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 5, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1386 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 5] 7
    ⟨1346325862, 45520262060, 592455274628,
    2187635086, 2294657331876, 208538475684,
    191145472, -99942943296, 228068343062,
    131377821470, -4407256⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 5] 7 (r1003 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 0, 3, 5] 6 (r1257 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 0, 3, 5] 5 (r1351 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 0, 3, 5] 4 (r1369 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 0, 3, 5] 3 (r1380 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 0, 3, 5] 2 (r1382 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 0, 3, 5] 1 (r1384 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 0, 3, 5] 0 (r1385 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 5] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1387 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 5] 8
    ⟨16890445040, 423084240936, 5147279723712,
    -374393892096, 17640130276104, -156858998856,
    3473200416, -716315174176, -420666484966,
    1330980254016, -110371464⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 5] 8 (r938 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 4] 8 (r996 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 0, 3, 5] 7 (r1386 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 0, 3, 5] 6 (r1257 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 0, 3, 5] 5 (r1351 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 0, 3, 5] 4 (r1369 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 0, 3, 5] 3 (r1380 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 0, 3, 5] 2 (r1382 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 0, 3, 5] 1 (r1384 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 0, 3, 5] 0 (r1385 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 5] 8) t
  exact u

private theorem r1388 : Row P [0, 0, 0, 0, 0, 0, 1, 3, 6, 6] 0
    ⟨0, 0, 0,
    0, 780, 1950,
    3822, 260, 12402,
    8580, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 3, 6, 6] 0 (r1004 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 3, 6, 6] 0) t
  exact u

private theorem r1389 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 6, 6] 1
    ⟨0, 0, 210,
    210, 6636, 14448,
    23352, 1400, 68544,
    47460, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 6, 6] 1 (r940 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 6] 1 (r1000 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 6, 5] 1 (r1000 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 3, 6, 6] 0 (r1388 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 6, 6] 1) t
  exact u

private theorem r1390 : Row P [0, 0, 0, 0, 0, 0, 0, 3, 6, 7] 0
    ⟨0, 0, 0,
    0, 147, 301,
    1275, 35, 2591,
    1610, 840⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 2, 6, 7] 0 (r941 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 7] 0 (r1001 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 6, 6] 0 (r1004 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 3, 6, 7] 0) t
  exact u

private theorem r1391 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 6] 6
    ⟨9922752, 649463500, 15404901890,
    971625165, 144864714162, 13616898106,
    333389975730, -2217171250, 39404079386,
    3273667460, -11760⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 6] 6 (r1006 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 0, 3, 6] 5 (r1259 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 0, 3, 6] 4 (r1353 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 0, 3, 6] 3 (r1371 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 0, 3, 6] 2 (r1382 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 0, 3, 6] 1 (r1389 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 0, 3, 6] 0 (r1390 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 6] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1392 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 6] 7
    ⟨143630662, 6732624990, 139457283980,
    1116235190, 1135038700026, 43330151886,
    2345603661555, -17234325514, 116542955067,
    35806527960, -507276⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 6] 7 (r943 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 5] 7 (r1003 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 0, 3, 6] 6 (r1391 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 0, 3, 6] 5 (r1259 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 0, 3, 6] 4 (r1353 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 0, 3, 6] 3 (r1371 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 0, 3, 6] 2 (r1382 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 0, 3, 6] 1 (r1389 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 0, 3, 6] 0 (r1390 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 6] 7) t
  exact u

private theorem r1393 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 7] 5
    ⟨47688, 6187280, 257415290,
    23917375, 4559617008, 463102244,
    25192055700, -34302320, 2438885524,
    49372540, 24186929760⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 7] 5 (r1008 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 0, 3, 7] 4 (r1261 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 0, 3, 7] 3 (r1355 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 0, 3, 7] 2 (r1373 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 0, 3, 7] 1 (r1384 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 0, 3, 7] 0 (r1390 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 7] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1394 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 7] 6
    ⟨879936, 73910880, 2487315888,
    121353756, 36727102032, 2219704176,
    177688235128, -290863360, 10458736028,
    609128720, 155700816380⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 7] 6 (r945 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 6] 6 (r1006 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 0, 3, 7] 5 (r1393 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 0, 3, 7] 4 (r1261 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 0, 3, 7] 3 (r1355 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 0, 3, 7] 2 (r1373 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 0, 3, 7] 1 (r1384 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 0, 3, 7] 0 (r1390 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 7] 6) t
  exact u

private theorem r1395 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 8] 4
    ⟨119, 38569, 2981090,
    335799, 93976302, 10306674,
    969951458, -385665, 90782188,
    463330, 2198999656⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 8] 4 (r1010 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 0, 3, 8] 3 (r1263 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 0, 3, 8] 2 (r1357 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 0, 3, 8] 1 (r1375 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 0, 3, 8] 0 (r1385 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 8] 4) t
  exact u

private theorem r1396 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 8] 5
    ⟨3637, 578565, 31968390,
    2389155, 790013331, 59542731,
    6884399025, -3675829, 445556487,
    7048860, 13975990224⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 8] 5 (r947 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 7] 5 (r1008 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 0, 3, 8] 4 (r1395 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 0, 3, 8] 3 (r1263 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 0, 3, 8] 2 (r1357 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 0, 3, 8] 1 (r1375 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 0, 3, 8] 0 (r1385 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 8] 5) t
  exact u

private theorem r1397 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 9] 3
    ⟨0, 128, 23534,
    3021, 1387470, 164542,
    25204760, -3052, 2427600,
    2254, 103804120⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 9] 3 (r1012 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 0, 3, 9] 2 (r1265 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 0, 3, 9] 1 (r1359 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 0, 3, 9] 0 (r1376 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 9] 3) t
  exact u

private theorem r1398 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 9] 4
    ⟨8, 3085, 303440,
    28520, 12513192, 1094932,
    181106016, -35203, 12780734,
    54096, 650922216⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 9] 4 (r949 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 8] 4 (r1010 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 0, 3, 9] 3 (r1397 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 0, 3, 9] 2 (r1265 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 0, 3, 9] 1 (r1359 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 0, 3, 9] 0 (r1376 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 9] 4) t
  exact u

private theorem r1399 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 10] 2
    ⟨0, 0, 105,
    15, 14742, 1904,
    491960, -14, 50932,
    0, 3391360⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 10] 2 (r1014 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 0, 3, 10] 1 (r1267 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 0, 3, 10] 0 (r1360 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 10] 2) t
  exact u

private theorem r1400 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 10] 3
    ⟨0, 9, 2044,
    225, 151368, 14961,
    3615290, -244, 280210,
    224, 20968360⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 10] 3 (r951 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 9] 3 (r1012 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 0, 3, 10] 2 (r1399 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 0, 3, 10] 1 (r1267 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 0, 3, 10] 0 (r1360 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 10] 3) t
  exact u

private theorem r1401 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 11] 1
    ⟨0, 0, 0,
    0, 98, 14,
    7546, 0, 882,
    0, 86240⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 11] 1 (r1016 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 0, 3, 11] 0 (r1268 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 11] 1) t
  exact u

private theorem r1402 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 11] 2
    ⟨0, 0, 8,
    1, 1372, 152,
    57792, -1, 5012,
    0, 525420⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 11] 2 (r953 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 10] 2 (r1014 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 0, 3, 11] 1 (r1401 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 0, 3, 11] 0 (r1268 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 11] 2) t
  exact u

private theorem r1403 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 3, 12] 0
    ⟨0, 0, 0,
    0, 0, 0,
    91, 0, 13,
    0, 1820⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 3, 12] 0 (r1017 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 3, 12] 0) t
  exact u

private theorem r1404 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 12] 1
    ⟨0, 0, 0,
    0, 8, 1,
    756, 0, 76,
    0, 10920⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 12] 1 (r955 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 11] 1 (r1016 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 0, 3, 12] 0 (r1403 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 12] 1) t
  exact u

private theorem r1405 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 3, 13] 0
    ⟨0, 0, 0,
    0, 0, 0,
    8, 0, 1,
    0, 196⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 2, 13] 0 (r956 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 12] 0 (r1017 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 3, 13] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1406 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 3] 12
    ⟨61747108124425416, -304065175600958310, 437806310225389952,
    -175869174986952216, -183467052840164688, -164495972737654488,
    37374561354481568, 244466184172889910, 1130649479500996,
    50835187113110400, -2757651606444224⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 3] 12 (r1019 P)
    (prepend_row 12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 3] 11 (r1270 P)
    (prepend_row (-66) [3, 0, 0, 0, 0, 0, 0, 0, 0, 3] 10 (r1362 P)
    (prepend_row 220 [4, 0, 0, 0, 0, 0, 0, 0, 0, 3] 9 (r1378 P)
    (prepend_row (-495) [5, 0, 0, 0, 0, 0, 0, 0, 0, 3] 8 (r1387 P)
    (prepend_row 792 [6, 0, 0, 0, 0, 0, 0, 0, 0, 3] 7 (r1392 P)
    (prepend_row (-924) [7, 0, 0, 0, 0, 0, 0, 0, 0, 3] 6 (r1394 P)
    (prepend_row 792 [8, 0, 0, 0, 0, 0, 0, 0, 0, 3] 5 (r1396 P)
    (prepend_row (-495) [9, 0, 0, 0, 0, 0, 0, 0, 0, 3] 4 (r1398 P)
    (prepend_row 220 [10, 0, 0, 0, 0, 0, 0, 0, 0, 3] 3 (r1400 P)
    (prepend_row (-66) [11, 0, 0, 0, 0, 0, 0, 0, 0, 3] 2 (r1402 P)
    (prepend_row 12 [12, 0, 0, 0, 0, 0, 0, 0, 0, 3] 1 (r1404 P)
    (prepend_row (-1) [13, 0, 0, 0, 0, 0, 0, 0, 0, 3] 0 (r1405 P)
    (done_row P))))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 3] 12) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1407 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 3] 13
    ⟨665722140691157550, -3845350605507280870, 5053999914016825044,
    121882710503916726, -2189350254021346962, -3107787625811085490,
    464313790516019154, 2105351250657828810, 218246497318213846,
    659673060098052000, -36210552084273576⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 2] 13 (r958 P)
    (prepend_row 13 [1, 0, 0, 0, 0, 0, 0, 0, 0, 3] 12 (r1406 P)
    (prepend_row (-78) [2, 0, 0, 0, 0, 0, 0, 0, 0, 3] 11 (r1270 P)
    (prepend_row 286 [3, 0, 0, 0, 0, 0, 0, 0, 0, 3] 10 (r1362 P)
    (prepend_row (-715) [4, 0, 0, 0, 0, 0, 0, 0, 0, 3] 9 (r1378 P)
    (prepend_row 1287 [5, 0, 0, 0, 0, 0, 0, 0, 0, 3] 8 (r1387 P)
    (prepend_row (-1716) [6, 0, 0, 0, 0, 0, 0, 0, 0, 3] 7 (r1392 P)
    (prepend_row 1716 [7, 0, 0, 0, 0, 0, 0, 0, 0, 3] 6 (r1394 P)
    (prepend_row (-1287) [8, 0, 0, 0, 0, 0, 0, 0, 0, 3] 5 (r1396 P)
    (prepend_row 715 [9, 0, 0, 0, 0, 0, 0, 0, 0, 3] 4 (r1398 P)
    (prepend_row (-286) [10, 0, 0, 0, 0, 0, 0, 0, 0, 3] 3 (r1400 P)
    (prepend_row 78 [11, 0, 0, 0, 0, 0, 0, 0, 0, 3] 2 (r1402 P)
    (prepend_row (-13) [12, 0, 0, 0, 0, 0, 0, 0, 0, 3] 1 (r1404 P)
    (prepend_row 1 [13, 0, 0, 0, 0, 0, 0, 0, 0, 3] 0 (r1405 P)
    (done_row P)))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 3] 13) t
  exact u

private theorem r1408 : Row P [0, 0, 0, 0, 0, 0, 4, 4, 4, 4] 0
    ⟨0, 0, 360,
    1080, 0, 11160,
    0, 3720, 0,
    6120, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 3, 4, 4, 4] 0 (r985 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 3, 4, 4] 0 (r985 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4, 3, 4] 0 (r985 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 4, 4, 4, 3] 0 (r985 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 4, 4, 4, 4] 0) t
  exact u

private theorem r1409 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 4, 4] 3
    ⟨1440, 325890, 4383540,
    6632010, 0, 59662890,
    0, 9929220, 0,
    36345330, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 4, 4, 4] 3 (r1021 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 4, 4, 4] 2 (r1272 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 4, 4, 4] 1 (r1364 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 4, 4, 4] 0 (r1408 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 4, 4] 3) t
  exact u

private theorem r1410 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 4, 4] 4
    ⟨35910, 3918810, 37991940,
    49897260, -5040, 372092952,
    0, 48761034, -22890,
    208306392, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 4] 4 (r987 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 3, 4] 4 (r987 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4, 3] 4 (r987 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 4, 4, 4] 3 (r1409 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 4, 4, 4] 2 (r1272 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 4, 4, 4] 1 (r1364 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 4, 4, 4] 0 (r1408 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 4, 4] 4) t
  exact u

private theorem r1411 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 4, 5] 2
    ⟨0, 3150, 115080,
    161070, 550830, 2805656,
    0, 492072, 2211580,
    2490796, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 4, 4, 5] 2 (r1023 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 4, 4, 5] 1 (r1274 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 4, 4, 5] 0 (r1365 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 4, 5] 2) t
  exact u

private theorem r1412 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 4, 5] 3
    ⟨210, 56896, 1127210,
    1387176, 3974040, 17752938,
    0, 2545032, 12326790,
    14066598, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 5] 3 (r989 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 3, 5] 3 (r989 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4, 4] 3 (r1021 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 4, 4, 5] 2 (r1411 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 4, 4, 5] 1 (r1274 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 4, 4, 5] 0 (r1365 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 4, 5] 3) t
  exact u

private theorem r1413 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 4, 6] 1
    ⟨0, 0, 1680,
    2100, 36960, 90384,
    120540, 15960, 212520,
    111132, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 4, 4, 6] 1 (r1025 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 4, 4, 6] 0 (r1275 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 4, 6] 1) t
  exact u

private theorem r1414 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 4, 6] 2
    ⟨0, 420, 22400,
    24500, 279930, 586376,
    748650, 84532, 1177330,
    619486, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 6] 2 (r991 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 3, 6] 2 (r991 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4, 5] 2 (r1023 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 4, 4, 6] 1 (r1413 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 4, 4, 6] 0 (r1275 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 4, 6] 2) t
  exact u

private theorem r1415 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 4, 7] 0
    ⟨0, 0, 0,
    0, 1170, 2106,
    10530, 390, 10530,
    3588, 9750⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 4, 4, 7] 0 (r1026 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 4, 7] 0) t
  exact u

private theorem r1416 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 4, 7] 1
    ⟨0, 0, 252,
    252, 9660, 14240,
    65590, 2100, 57960,
    19746, 54950⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 7] 1 (r993 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 3, 7] 1 (r993 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4, 6] 1 (r1025 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 4, 4, 7] 0 (r1415 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 4, 7] 1) t
  exact u

private theorem r1417 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 4, 8] 0
    ⟨0, 0, 0,
    0, 210, 266,
    2940, 42, 1960,
    496, 5670⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 4, 8] 0 (r994 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 3, 8] 0 (r994 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4, 7] 0 (r1026 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 4, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1418 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4, 4] 7
    ⟨1931821080, 62414379650, 497761974850,
    115224904830, -2289179550, 1414421662864,
    245384160, -226001699322, -7006712860,
    1218818620544, -5690370⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 4, 4] 7 (r1028 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 0, 4, 4] 6 (r1277 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 0, 4, 4] 5 (r1367 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 0, 4, 4] 4 (r1410 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 0, 4, 4] 3 (r1412 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 0, 4, 4] 2 (r1414 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 0, 4, 4] 1 (r1416 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 0, 4, 4] 0 (r1417 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4, 4] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1419 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 4] 8
    ⟨23989006440, 570153801924, 4254525374960,
    446109939464, -35157904740, 9020273423112,
    4454016280, -1753261041812, -85989205960,
    8133464843182, -142316230⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 4] 8 (r996 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 3] 8 (r996 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 0, 4, 4] 7 (r1418 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 0, 4, 4] 6 (r1277 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 0, 4, 4] 5 (r1367 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 0, 4, 4] 4 (r1410 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 0, 4, 4] 3 (r1412 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 0, 4, 4] 2 (r1414 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 0, 4, 4] 1 (r1416 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 0, 4, 4] 0 (r1417 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 4] 8) t
  exact u

private theorem r1420 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 5, 5] 1
    ⟨0, 0, 1960,
    2940, 23408, 118104,
    0, 23940, 156744,
    156744, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 4, 5, 5] 1 (r1030 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 4, 5, 5] 0 (r1278 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 5, 5] 1) t
  exact u

private theorem r1421 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 5, 5] 2
    ⟨0, 560, 25508,
    34006, 171444, 757092,
    0, 127344, 869400,
    873012, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 5] 2 (r998 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4, 5] 2 (r1023 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 5, 4] 2 (r1023 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 4, 5, 5] 1 (r1420 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 4, 5, 5] 0 (r1278 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 5, 5] 2) t
  exact u

private theorem r1422 : Row P [0, 0, 0, 0, 0, 0, 1, 4, 5, 6] 0
    ⟨0, 0, 0,
    0, 975, 3575,
    3003, 780, 9997,
    6994, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 4, 5, 6] 0 (r1031 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 4, 5, 6] 0) t
  exact u

private theorem r1423 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 5, 6] 1
    ⟨0, 0, 350,
    455, 7602, 23576,
    18312, 4200, 54964,
    38458, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 6] 1 (r1000 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4, 6] 1 (r1025 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 5, 5] 1 (r1030 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 4, 5, 6] 0 (r1422 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 5, 6] 1) t
  exact u

private theorem r1424 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 5, 7] 0
    ⟨0, 0, 0,
    0, 231, 553,
    1673, 105, 2451,
    1254, 1330⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 5, 7] 0 (r1001 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 4, 7] 0 (r1026 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 5, 6] 0 (r1031 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 5, 7] 0) t
  exact u

private theorem r1425 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4, 5] 6
    ⟨18956532, 1181129320, 17229539600,
    5674088280, 57917721246, 82774559518,
    1624658, -7222133730, 77164420746,
    96590665164, -18620⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 4, 5] 6 (r1033 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 0, 4, 5] 5 (r1280 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 0, 4, 5] 4 (r1369 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 0, 4, 5] 3 (r1412 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 0, 4, 5] 2 (r1421 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 0, 4, 5] 1 (r1423 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 0, 4, 5] 0 (r1424 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4, 5] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1426 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 5] 7
    ⟨269629850, 11954710320, 151998069678,
    36310934226, 443872385922, 546728160888,
    38018176, -59787791616, 449123378669,
    625064633375, -801514⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 5] 7 (r1003 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 4] 7 (r1028 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 0, 4, 5] 6 (r1425 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 0, 4, 5] 5 (r1280 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 0, 4, 5] 4 (r1369 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 0, 4, 5] 3 (r1412 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 0, 4, 5] 2 (r1421 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 0, 4, 5] 1 (r1423 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 0, 4, 5] 0 (r1424 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 5] 7) t
  exact u

private theorem r1427 : Row P [0, 0, 0, 0, 0, 0, 0, 4, 6, 6] 0
    ⟨0, 0, 0,
    0, 210, 700,
    756, 140, 2492,
    1736, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 3, 6, 6] 0 (r1004 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 5, 6] 0 (r1031 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 6, 5] 0 (r1031 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 4, 6, 6] 0) t
  exact u

private theorem r1428 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4, 6] 5
    ⟨115836, 14347060, 390133870,
    130805255, 3738638190, 2753450840,
    9315600084, -143117240, 7093855888,
    4088374654, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 4, 6] 5 (r1035 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 0, 4, 6] 4 (r1282 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 0, 4, 6] 3 (r1371 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 0, 4, 6] 2 (r1414 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 0, 4, 6] 1 (r1423 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 0, 4, 6] 0 (r1427 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4, 6] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1429 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 6] 6
    ⟨2086602, 166394970, 3653432790,
    974188110, 29334770052, 18669181566,
    64335525106, -1269767170, 41576683076,
    25957120580, -2170⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 6] 6 (r1006 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 5] 6 (r1033 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 0, 4, 6] 5 (r1428 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 0, 4, 6] 4 (r1282 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 0, 4, 6] 3 (r1371 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 0, 4, 6] 2 (r1414 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 0, 4, 6] 1 (r1423 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 0, 4, 6] 0 (r1427 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 6] 6) t
  exact u

private theorem r1430 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4, 7] 4
    ⟨357, 110862, 5910366,
    1936209, 119248206, 63482230,
    734869478, -1956000, 333027786,
    120533304, 669692380⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 4, 7] 4 (r1037 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 0, 4, 7] 3 (r1284 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 0, 4, 7] 2 (r1373 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 0, 4, 7] 1 (r1416 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 0, 4, 7] 0 (r1424 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4, 7] 4) t
  exact u

private theorem r1431 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 7] 5
    ⟨10578, 1604430, 61061360,
    16558190, 970617258, 447098094,
    5078531354, -19198310, 1956912034,
    752014000, 4237064020⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 7] 5 (r1008 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 6] 5 (r1035 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 0, 4, 7] 4 (r1430 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 0, 4, 7] 3 (r1284 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 0, 4, 7] 2 (r1373 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 0, 4, 7] 1 (r1416 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 0, 4, 7] 0 (r1424 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 7] 5) t
  exact u

private theorem r1432 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4, 8] 3
    ⟨0, 448, 59264,
    19026, 2443560, 1084237,
    29607060, -18312, 10668140,
    2775794, 62991180⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 4, 8] 3 (r1039 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 0, 4, 8] 2 (r1286 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 0, 4, 8] 1 (r1375 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 0, 4, 8] 0 (r1417 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4, 8] 3) t
  exact u

private theorem r1433 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 8] 4
    ⟨28, 10335, 730310,
    198410, 21153972, 8122422,
    205377284, -214323, 62707981,
    17026285, 393230404⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 8] 4 (r1010 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 7] 4 (r1037 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 0, 4, 8] 3 (r1432 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 0, 4, 8] 2 (r1286 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 0, 4, 8] 1 (r1375 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 0, 4, 8] 0 (r1417 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 8] 4) t
  exact u

private theorem r1434 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4, 9] 2
    ⟨0, 0, 330,
    105, 34230, 13706,
    807940, -98, 262500,
    53186, 3075380⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 4, 9] 2 (r1041 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 0, 4, 9] 1 (r1288 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 0, 4, 9] 0 (r1376 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4, 9] 2) t
  exact u

private theorem r1435 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 9] 3
    ⟨0, 36, 6070,
    1656, 333060, 115173,
    5652920, -1708, 1541260,
    320858, 18930730⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 9] 3 (r1012 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 8] 3 (r1039 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 0, 4, 9] 2 (r1434 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 0, 4, 9] 1 (r1288 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 0, 4, 9] 0 (r1376 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 9] 3) t
  exact u

private theorem r1436 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4, 10] 1
    ⟨0, 0, 0,
    0, 294, 112,
    16660, 0, 5292,
    882, 103880⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 4, 10] 1 (r1043 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 0, 4, 10] 0 (r1289 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4, 10] 1) t
  exact u

private theorem r1437 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 10] 2
    ⟨0, 0, 29,
    8, 3822, 1251,
    118510, -8, 31010,
    5236, 630140⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 10] 2 (r1014 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 9] 2 (r1041 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 0, 4, 10] 1 (r1436 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 0, 4, 10] 0 (r1289 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 10] 2) t
  exact u

private theorem r1438 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 4, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    273, 0, 91,
    13, 2730⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 4, 11] 0 (r1044 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 4, 11] 0) t
  exact u

private theorem r1439 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 11] 1
    ⟨0, 0, 0,
    0, 28, 9,
    2002, 0, 532,
    76, 16310⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 11] 1 (r1016 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 10] 1 (r1043 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 0, 4, 11] 0 (r1438 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 11] 1) t
  exact u

private theorem r1440 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 4, 12] 0
    ⟨0, 0, 0,
    0, 0, 0,
    28, 0, 8,
    1, 350⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 3, 12] 0 (r1017 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 11] 0 (r1044 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 4, 12] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1441 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 4] 11
    ⟨1018638085055976, 2250321585726060, 59230956697097570,
    -36432485874681820, -2936078485560990, -96163389930085170,
    569096982545252, 16730392083543600, -2927763884485328,
    24451150016795054, -35696788484000⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 4] 11 (r1046 P)
    (prepend_row 11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 4] 10 (r1291 P)
    (prepend_row (-55) [3, 0, 0, 0, 0, 0, 0, 0, 0, 4] 9 (r1378 P)
    (prepend_row 165 [4, 0, 0, 0, 0, 0, 0, 0, 0, 4] 8 (r1419 P)
    (prepend_row (-330) [5, 0, 0, 0, 0, 0, 0, 0, 0, 4] 7 (r1426 P)
    (prepend_row 462 [6, 0, 0, 0, 0, 0, 0, 0, 0, 4] 6 (r1429 P)
    (prepend_row (-462) [7, 0, 0, 0, 0, 0, 0, 0, 0, 4] 5 (r1431 P)
    (prepend_row 330 [8, 0, 0, 0, 0, 0, 0, 0, 0, 4] 4 (r1433 P)
    (prepend_row (-165) [9, 0, 0, 0, 0, 0, 0, 0, 0, 4] 3 (r1435 P)
    (prepend_row 55 [10, 0, 0, 0, 0, 0, 0, 0, 0, 4] 2 (r1437 P)
    (prepend_row (-11) [11, 0, 0, 0, 0, 0, 0, 0, 0, 4] 1 (r1439 P)
    (prepend_row 1 [12, 0, 0, 0, 0, 0, 0, 0, 0, 4] 0 (r1440 P)
    (done_row P)))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 4] 11) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1442 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 4] 12
    ⟨11315781979826940, 4767771144878280, 543195708647804828,
    -332040125173089564, -36136802092057884, -882452121680443524,
    7326456252643584, 166869082826805744, -27585436238356374,
    231692906948145314, -496325806538856⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 3] 12 (r1019 P)
    (prepend_row 12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4] 11 (r1441 P)
    (prepend_row (-66) [2, 0, 0, 0, 0, 0, 0, 0, 0, 4] 10 (r1291 P)
    (prepend_row 220 [3, 0, 0, 0, 0, 0, 0, 0, 0, 4] 9 (r1378 P)
    (prepend_row (-495) [4, 0, 0, 0, 0, 0, 0, 0, 0, 4] 8 (r1419 P)
    (prepend_row 792 [5, 0, 0, 0, 0, 0, 0, 0, 0, 4] 7 (r1426 P)
    (prepend_row (-924) [6, 0, 0, 0, 0, 0, 0, 0, 0, 4] 6 (r1429 P)
    (prepend_row 792 [7, 0, 0, 0, 0, 0, 0, 0, 0, 4] 5 (r1431 P)
    (prepend_row (-495) [8, 0, 0, 0, 0, 0, 0, 0, 0, 4] 4 (r1433 P)
    (prepend_row 220 [9, 0, 0, 0, 0, 0, 0, 0, 0, 4] 3 (r1435 P)
    (prepend_row (-66) [10, 0, 0, 0, 0, 0, 0, 0, 0, 4] 2 (r1437 P)
    (prepend_row 12 [11, 0, 0, 0, 0, 0, 0, 0, 0, 4] 1 (r1439 P)
    (prepend_row (-1) [12, 0, 0, 0, 0, 0, 0, 0, 0, 4] 0 (r1440 P)
    (done_row P))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 4] 12) t
  exact u

private theorem r1443 : Row P [0, 0, 0, 0, 0, 0, 1, 5, 5, 5] 0
    ⟨0, 0, 0,
    0, 780, 4680,
    0, 1170, 7488,
    7488, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 5, 5, 5] 0 (r1047 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 5, 5, 5] 0) t
  exact u

private theorem r1444 : Row P [0, 0, 0, 0, 0, 0, 0, 5, 5, 5] 1
    ⟨0, 0, 420,
    630, 5796, 29988,
    0, 6300, 41076,
    41076, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 5, 5] 1 (r1030 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 4, 5] 1 (r1030 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 5, 4] 1 (r1030 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 5, 5, 5] 0 (r1443 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5, 5, 5] 1) t
  exact u

private theorem r1445 : Row P [0, 0, 0, 0, 0, 0, 0, 5, 5, 6] 0
    ⟨0, 0, 0,
    0, 210, 910,
    462, 210, 2114,
    1652, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 4, 5, 6] 0 (r1031 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 4, 6] 0 (r1031 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 5, 5, 5] 0 (r1047 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 5, 5, 6] 0) t
  exact u

private theorem r1446 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 5, 5] 5
    ⟨153356, 18770640, 423339420,
    205248330, 2238626040, 4342906400,
    6468, -216015240, 7610221696,
    8120704228, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 5, 5] 5 (r1049 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 0, 5, 5] 4 (r1293 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 0, 5, 5] 3 (r1380 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 0, 5, 5] 2 (r1421 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 0, 5, 5] 1 (r1444 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 0, 5, 5] 0 (r1445 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 5, 5] 5) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1447 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 5, 5] 6
    ⟨2745652, 215991300, 3915289840,
    1584530920, 17279095848, 30271993584,
    254744, -1928698800, 46371763324,
    51224721280, -2660⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 5] 6 (r1033 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 4] 6 (r1033 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 0, 5, 5] 5 (r1446 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 0, 5, 5] 4 (r1293 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 0, 5, 5] 3 (r1380 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 0, 5, 5] 2 (r1421 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 0, 5, 5] 1 (r1444 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 0, 5, 5] 0 (r1445 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 5, 5] 6) t
  exact u

private theorem r1448 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 5, 6] 4
    ⟨595, 182084, 7674814,
    3993969, 90055056, 132067852,
    208946892, -3922800, 464632364,
    360382652, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 5, 6] 4 (r1051 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 0, 5, 6] 3 (r1295 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 0, 5, 6] 2 (r1382 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 0, 5, 6] 1 (r1423 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 0, 5, 6] 0 (r1445 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 5, 6] 4) t
  exact u

private theorem r1449 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 5, 6] 5
    ⟨17444, 2601480, 77784140,
    35220500, 717210690, 955977960,
    1417279920, -38715460, 2818922820,
    2237580240, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 6] 5 (r1035 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 5] 5 (r1049 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 0, 5, 6] 4 (r1448 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 0, 5, 6] 3 (r1295 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 0, 5, 6] 2 (r1382 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 0, 5, 6] 1 (r1423 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 0, 5, 6] 0 (r1445 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 5, 6] 5) t
  exact u

private theorem r1450 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 5, 7] 3
    ⟨0, 896, 93634,
    48195, 2505612, 2771192,
    17233132, -45780, 19089024,
    11092956, 14816060⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 5, 7] 3 (r1053 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 0, 5, 7] 2 (r1297 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 0, 5, 7] 1 (r1384 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 0, 5, 7] 0 (r1424 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 5, 7] 3) t
  exact u

private theorem r1451 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 5, 7] 4
    ⟨56, 20322, 1126720,
    513976, 21147432, 21222528,
    116746952, -537450, 114797704,
    67860640, 92199940⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 7] 4 (r1037 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 6] 4 (r1051 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 0, 5, 7] 3 (r1450 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 0, 5, 7] 2 (r1297 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 0, 5, 7] 1 (r1384 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 0, 5, 7] 0 (r1424 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 5, 7] 4) t
  exact u

private theorem r1452 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 5, 8] 2
    ⟨0, 0, 630,
    315, 46137, 41454,
    727538, -294, 581728,
    265930, 1442896⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 5, 8] 2 (r1055 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 0, 5, 8] 1 (r1299 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 0, 5, 8] 0 (r1385 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 5, 8] 2) t
  exact u

private theorem r1453 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 5, 8] 3
    ⟨0, 84, 11265,
    5040, 435558, 353763,
    4934776, -5124, 3466109,
    1602755, 8854076⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 8] 3 (r1039 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 7] 3 (r1053 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 0, 5, 8] 2 (r1452 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 0, 5, 8] 1 (r1299 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 0, 5, 8] 0 (r1385 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 5, 8] 3) t
  exact u

private theorem r1454 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 5, 9] 1
    ⟨0, 0, 0,
    0, 504, 392,
    20874, 0, 14112,
    5292, 72912⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 5, 9] 1 (r1057 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 0, 5, 9] 0 (r1300 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 5, 9] 1) t
  exact u

private theorem r1455 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 5, 9] 2
    ⟨0, 0, 64,
    28, 6313, 4416,
    142296, -28, 83294,
    31416, 440916⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 9] 2 (r1041 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 8] 2 (r1055 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 0, 5, 9] 1 (r1454 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 0, 5, 9] 0 (r1300 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 5, 9] 2) t
  exact u

private theorem r1456 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 5, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    455, 0, 286,
    91, 2548⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 5, 10] 0 (r1058 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 5, 10] 0) t
  exact u

private theorem r1457 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 5, 10] 1
    ⟨0, 0, 0,
    0, 57, 36,
    3136, 0, 1672,
    532, 15176⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 10] 1 (r1043 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 9] 1 (r1057 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 0, 5, 10] 0 (r1456 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 5, 10] 1) t
  exact u

private theorem r1458 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 5, 11] 0
    ⟨0, 0, 0,
    0, 0, 0,
    56, 0, 29,
    8, 406⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 4, 11] 0 (r1044 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 10] 0 (r1058 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 5, 11] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1459 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 5] 10
    ⟨11837684727792, 149237787920760, 2817730111853160,
    -1019139464347200, 8934895978444170, -5528787894597240,
    6501923014496, 431372509924860, -6239820864166456,
    1364608052681888, -335544675284⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 5] 10 (r1060 P)
    (prepend_row 10 [2, 0, 0, 0, 0, 0, 0, 0, 0, 5] 9 (r1302 P)
    (prepend_row (-45) [3, 0, 0, 0, 0, 0, 0, 0, 0, 5] 8 (r1387 P)
    (prepend_row 120 [4, 0, 0, 0, 0, 0, 0, 0, 0, 5] 7 (r1426 P)
    (prepend_row (-210) [5, 0, 0, 0, 0, 0, 0, 0, 0, 5] 6 (r1447 P)
    (prepend_row 252 [6, 0, 0, 0, 0, 0, 0, 0, 0, 5] 5 (r1449 P)
    (prepend_row (-210) [7, 0, 0, 0, 0, 0, 0, 0, 0, 5] 4 (r1451 P)
    (prepend_row 120 [8, 0, 0, 0, 0, 0, 0, 0, 0, 5] 3 (r1453 P)
    (prepend_row (-45) [9, 0, 0, 0, 0, 0, 0, 0, 0, 5] 2 (r1455 P)
    (prepend_row 10 [10, 0, 0, 0, 0, 0, 0, 0, 0, 5] 1 (r1457 P)
    (prepend_row (-1) [11, 0, 0, 0, 0, 0, 0, 0, 0, 5] 0 (r1458 P)
    (done_row P))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 5] 10) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1460 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 5] 11
    ⟨137907451442376, 1267768314357930, 25559709417700920,
    -10096698824649360, 73295958788297630, -50925172088274330,
    87971019931032, 4528388035550610, -53382199339435358,
    13048360540155444, -5049087705984⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 4] 11 (r1046 P)
    (prepend_row 11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 5] 10 (r1459 P)
    (prepend_row (-55) [2, 0, 0, 0, 0, 0, 0, 0, 0, 5] 9 (r1302 P)
    (prepend_row 165 [3, 0, 0, 0, 0, 0, 0, 0, 0, 5] 8 (r1387 P)
    (prepend_row (-330) [4, 0, 0, 0, 0, 0, 0, 0, 0, 5] 7 (r1426 P)
    (prepend_row 462 [5, 0, 0, 0, 0, 0, 0, 0, 0, 5] 6 (r1447 P)
    (prepend_row (-462) [6, 0, 0, 0, 0, 0, 0, 0, 0, 5] 5 (r1449 P)
    (prepend_row 330 [7, 0, 0, 0, 0, 0, 0, 0, 0, 5] 4 (r1451 P)
    (prepend_row (-165) [8, 0, 0, 0, 0, 0, 0, 0, 0, 5] 3 (r1453 P)
    (prepend_row 55 [9, 0, 0, 0, 0, 0, 0, 0, 0, 5] 2 (r1455 P)
    (prepend_row (-11) [10, 0, 0, 0, 0, 0, 0, 0, 0, 5] 1 (r1457 P)
    (prepend_row 1 [11, 0, 0, 0, 0, 0, 0, 0, 0, 5] 0 (r1458 P)
    (done_row P)))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 5] 11) t
  exact u

private theorem r1461 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 6, 6] 3
    ⟨0, 1120, 107030,
    64470, 2204160, 3714200,
    7910784, -61040, 21948808,
    16637404, 0⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 6, 6] 3 (r1062 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 0, 6, 6] 2 (r1304 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 0, 6, 6] 1 (r1389 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 0, 6, 6] 0 (r1427 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 6, 6] 3) t
  exact u

private theorem r1462 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 6, 6] 4
    ⟨70, 25284, 1277416,
    691138, 18369498, 28580664,
    52706640, -717080, 132793920,
    101742480, 0⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 6] 4 (r1051 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6, 5] 4 (r1051 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 0, 6, 6] 3 (r1461 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 0, 6, 6] 2 (r1304 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 0, 6, 6] 1 (r1389 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 0, 6, 6] 0 (r1427 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 6, 6] 4) t
  exact u

private theorem r1463 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 6, 7] 2
    ⟨0, 0, 840,
    525, 45102, 69286,
    406530, -490, 795326,
    531860, 275940⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 6, 7] 2 (r1064 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 0, 6, 7] 1 (r1306 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 0, 6, 7] 0 (r1390 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 6, 7] 2) t
  exact u

private theorem r1464 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 6, 7] 3
    ⟨0, 126, 14820,
    8442, 417792, 594150,
    2693804, -8540, 4763134,
    3205000, 1689310⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 7] 3 (r1053 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6, 6] 3 (r1062 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 0, 6, 7] 2 (r1463 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 0, 6, 7] 1 (r1306 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 0, 6, 7] 0 (r1390 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 6, 7] 3) t
  exact u

private theorem r1465 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 6, 8] 1
    ⟨0, 0, 0,
    0, 588, 784,
    16058, 0, 22932,
    13230, 27832⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 6, 8] 1 (r1066 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 0, 6, 8] 0 (r1307 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 6, 8] 1) t
  exact u

private theorem r1466 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 6, 8] 2
    ⟨0, 0, 98,
    56, 7197, 8862,
    106335, -56, 135723,
    78540, 167916⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 8] 2 (r1055 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6, 7] 2 (r1064 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 0, 6, 8] 1 (r1465 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 0, 6, 8] 0 (r1307 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 6, 8] 2) t
  exact u

private theorem r1467 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 6, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    468, 0, 546,
    273, 1456⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 6, 9] 0 (r1067 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 6, 9] 0) t
  exact u

private theorem r1468 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 6, 9] 1
    ⟨0, 0, 0,
    0, 78, 84,
    3106, 0, 3192,
    1596, 8652⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 9] 1 (r1057 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6, 8] 1 (r1066 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 0, 6, 9] 0 (r1467 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 6, 9] 1) t
  exact u

private theorem r1469 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 6, 10] 0
    ⟨0, 0, 0,
    0, 0, 0,
    71, 0, 64,
    28, 308⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 5, 10] 0 (r1058 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6, 9] 0 (r1067 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 6, 10] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1470 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 6] 9
    ⟨101942064504, 2837446736544, 72298536936696,
    -16617698636616, 542883671360730, -154639782584028,
    1093906003520344, 6973569025920, -389494525694764,
    38709596294852, -2334676148⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 6] 9 (r1069 P)
    (prepend_row 9 [2, 0, 0, 0, 0, 0, 0, 0, 0, 6] 8 (r1309 P)
    (prepend_row (-36) [3, 0, 0, 0, 0, 0, 0, 0, 0, 6] 7 (r1392 P)
    (prepend_row 84 [4, 0, 0, 0, 0, 0, 0, 0, 0, 6] 6 (r1429 P)
    (prepend_row (-126) [5, 0, 0, 0, 0, 0, 0, 0, 0, 6] 5 (r1449 P)
    (prepend_row 126 [6, 0, 0, 0, 0, 0, 0, 0, 0, 6] 4 (r1462 P)
    (prepend_row (-84) [7, 0, 0, 0, 0, 0, 0, 0, 0, 6] 3 (r1464 P)
    (prepend_row 36 [8, 0, 0, 0, 0, 0, 0, 0, 0, 6] 2 (r1466 P)
    (prepend_row (-9) [9, 0, 0, 0, 0, 0, 0, 0, 0, 6] 1 (r1468 P)
    (prepend_row 1 [10, 0, 0, 0, 0, 0, 0, 0, 0, 6] 0 (r1469 P)
    (done_row P)))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 6] 9) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1471 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 6] 10
    ⟨1272830330016, 27343997324280, 668289592340370,
    -174976037906040, 4507396356262590, -1460644314431190,
    8355057348727628, 77082433548120, -3359178443917758,
    379081097795484, -39282764514⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 5] 10 (r1060 P)
    (prepend_row 10 [1, 0, 0, 0, 0, 0, 0, 0, 0, 6] 9 (r1470 P)
    (prepend_row (-45) [2, 0, 0, 0, 0, 0, 0, 0, 0, 6] 8 (r1309 P)
    (prepend_row 120 [3, 0, 0, 0, 0, 0, 0, 0, 0, 6] 7 (r1392 P)
    (prepend_row (-210) [4, 0, 0, 0, 0, 0, 0, 0, 0, 6] 6 (r1429 P)
    (prepend_row 252 [5, 0, 0, 0, 0, 0, 0, 0, 0, 6] 5 (r1449 P)
    (prepend_row (-210) [6, 0, 0, 0, 0, 0, 0, 0, 0, 6] 4 (r1462 P)
    (prepend_row 120 [7, 0, 0, 0, 0, 0, 0, 0, 0, 6] 3 (r1464 P)
    (prepend_row (-45) [8, 0, 0, 0, 0, 0, 0, 0, 0, 6] 2 (r1466 P)
    (prepend_row 10 [9, 0, 0, 0, 0, 0, 0, 0, 0, 6] 1 (r1468 P)
    (prepend_row (-1) [10, 0, 0, 0, 0, 0, 0, 0, 0, 6] 0 (r1469 P)
    (done_row P))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 6] 10) t
  exact u

private theorem r1472 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 7, 7] 1
    ⟨0, 0, 0,
    0, 588, 980,
    11788, 0, 26460,
    17640, 8960⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 7, 7] 1 (r1071 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 0, 7, 7] 0 (r1310 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 7, 7] 1) t
  exact u

private theorem r1473 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 7, 7] 2
    ⟨0, 0, 112,
    70, 7128, 11088,
    76768, -70, 156728,
    104720, 53960⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6, 7] 2 (r1064 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 7, 6] 2 (r1064 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 0, 7, 7] 1 (r1472 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 0, 7, 7] 0 (r1310 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 7, 7] 2) t
  exact u

private theorem r1474 : Row P [0, 0, 0, 0, 0, 0, 0, 1, 7, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    364, 0, 728,
    455, 533⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 7, 8] 0 (r1072 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 7, 8] 0) t
  exact u

private theorem r1475 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 7, 8] 1
    ⟨0, 0, 0,
    0, 84, 126,
    2353, 0, 4256,
    2660, 3161⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6, 8] 1 (r1066 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 7, 7] 1 (r1071 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 0, 7, 8] 0 (r1474 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 7, 8] 1) t
  exact u

private theorem r1476 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 7, 9] 0
    ⟨0, 0, 0,
    0, 0, 0,
    64, 0, 98,
    56, 153⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 6, 9] 0 (r1067 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 7, 8] 0 (r1072 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 7, 9] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1477 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 7] 8
    ⟨660927792, 33904207512, 1238305201728,
    -188983066608, 16587897414480, -2813328038304,
    77602254800344, 80278278780, -12355534782052,
    724520377616, 71125333925118⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 7] 8 (r1074 P)
    (prepend_row 8 [2, 0, 0, 0, 0, 0, 0, 0, 0, 7] 7 (r1312 P)
    (prepend_row (-28) [3, 0, 0, 0, 0, 0, 0, 0, 0, 7] 6 (r1394 P)
    (prepend_row 56 [4, 0, 0, 0, 0, 0, 0, 0, 0, 7] 5 (r1431 P)
    (prepend_row (-70) [5, 0, 0, 0, 0, 0, 0, 0, 0, 7] 4 (r1451 P)
    (prepend_row 56 [6, 0, 0, 0, 0, 0, 0, 0, 0, 7] 3 (r1464 P)
    (prepend_row (-28) [7, 0, 0, 0, 0, 0, 0, 0, 0, 7] 2 (r1473 P)
    (prepend_row 8 [8, 0, 0, 0, 0, 0, 0, 0, 0, 7] 1 (r1475 P)
    (prepend_row (-1) [9, 0, 0, 0, 0, 0, 0, 0, 0, 7] 0 (r1476 P)
    (done_row P))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 7] 8) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1478 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] 9
    ⟨9128662704, 358018534440, 11834030225808,
    -2134904486148, 139887814021110, -27556802977662,
    592554234510828, 947923169004, -108124962936138,
    7347876863124, 501300411378626⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 6] 9 (r1069 P)
    (prepend_row 9 [1, 0, 0, 0, 0, 0, 0, 0, 0, 7] 8 (r1477 P)
    (prepend_row (-36) [2, 0, 0, 0, 0, 0, 0, 0, 0, 7] 7 (r1312 P)
    (prepend_row 84 [3, 0, 0, 0, 0, 0, 0, 0, 0, 7] 6 (r1394 P)
    (prepend_row (-126) [4, 0, 0, 0, 0, 0, 0, 0, 0, 7] 5 (r1431 P)
    (prepend_row 126 [5, 0, 0, 0, 0, 0, 0, 0, 0, 7] 4 (r1451 P)
    (prepend_row (-84) [6, 0, 0, 0, 0, 0, 0, 0, 0, 7] 3 (r1464 P)
    (prepend_row 36 [7, 0, 0, 0, 0, 0, 0, 0, 0, 7] 2 (r1473 P)
    (prepend_row (-9) [8, 0, 0, 0, 0, 0, 0, 0, 0, 7] 1 (r1475 P)
    (prepend_row 1 [9, 0, 0, 0, 0, 0, 0, 0, 0, 7] 0 (r1476 P)
    (done_row P)))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 7] 9) t
  exact u

private theorem r1479 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 8, 8] 0
    ⟨0, 0, 0,
    0, 0, 0,
    56, 0, 112,
    70, 82⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 7, 8] 0 (r1072 P)
    (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 8, 7] 0 (r1072 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 8, 8] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1480 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 8] 7
    ⟨3163797, 288219435, 15530683343,
    -1584149329, 337977570273, -37098262572,
    2812282894204, 686911365, -261739425682,
    9889332005, 6018355090223⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 8] 7 (r1076 P)
    (prepend_row 7 [2, 0, 0, 0, 0, 0, 0, 0, 0, 8] 6 (r1314 P)
    (prepend_row (-21) [3, 0, 0, 0, 0, 0, 0, 0, 0, 8] 5 (r1396 P)
    (prepend_row 35 [4, 0, 0, 0, 0, 0, 0, 0, 0, 8] 4 (r1433 P)
    (prepend_row (-35) [5, 0, 0, 0, 0, 0, 0, 0, 0, 8] 3 (r1453 P)
    (prepend_row 21 [6, 0, 0, 0, 0, 0, 0, 0, 0, 8] 2 (r1466 P)
    (prepend_row (-7) [7, 0, 0, 0, 0, 0, 0, 0, 0, 8] 1 (r1475 P)
    (prepend_row 1 [8, 0, 0, 0, 0, 0, 0, 0, 0, 8] 0 (r1479 P)
    (done_row P)))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 8] 7) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1481 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 8] 8
    ⟨50943060, 3381326550, 156007008360,
    -19682252856, 2916474102612, -382592833392,
    21526812099360, 8898528870, -2342646514740,
    105481481364, 41863718603165⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 7] 8 (r1074 P)
    (prepend_row 8 [1, 0, 0, 0, 0, 0, 0, 0, 0, 8] 7 (r1480 P)
    (prepend_row (-28) [2, 0, 0, 0, 0, 0, 0, 0, 0, 8] 6 (r1314 P)
    (prepend_row 56 [3, 0, 0, 0, 0, 0, 0, 0, 0, 8] 5 (r1396 P)
    (prepend_row (-70) [4, 0, 0, 0, 0, 0, 0, 0, 0, 8] 4 (r1433 P)
    (prepend_row 56 [5, 0, 0, 0, 0, 0, 0, 0, 0, 8] 3 (r1453 P)
    (prepend_row (-28) [6, 0, 0, 0, 0, 0, 0, 0, 0, 8] 2 (r1466 P)
    (prepend_row 8 [7, 0, 0, 0, 0, 0, 0, 0, 0, 8] 1 (r1475 P)
    (prepend_row (-1) [8, 0, 0, 0, 0, 0, 0, 0, 0, 8] 0 (r1479 P)
    (done_row P))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 8] 8) t
  exact u

private theorem r1482 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 9] 6
    ⟨10342, 1775070, 148037560,
    -9775200, 5104108380, -369859560,
    69080291044, 4343640, -4109494642,
    102350756, 264308656038⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 9] 6 (r1078 P)
    (prepend_row 6 [2, 0, 0, 0, 0, 0, 0, 0, 0, 9] 5 (r1316 P)
    (prepend_row (-15) [3, 0, 0, 0, 0, 0, 0, 0, 0, 9] 4 (r1398 P)
    (prepend_row 20 [4, 0, 0, 0, 0, 0, 0, 0, 0, 9] 3 (r1435 P)
    (prepend_row (-15) [5, 0, 0, 0, 0, 0, 0, 0, 0, 9] 2 (r1455 P)
    (prepend_row 6 [6, 0, 0, 0, 0, 0, 0, 0, 0, 9] 1 (r1468 P)
    (prepend_row (-1) [7, 0, 0, 0, 0, 0, 0, 0, 0, 9] 0 (r1476 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 9] 6) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1483 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 9] 7
    ⟨215005, 24142685, 1602682067,
    -139980981, 45602741793, -4115087536,
    532333890740, 64747431, -38069904320,
    1176711991, 1813245662540⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 8] 7 (r1076 P)
    (prepend_row 7 [1, 0, 0, 0, 0, 0, 0, 0, 0, 9] 6 (r1482 P)
    (prepend_row (-21) [2, 0, 0, 0, 0, 0, 0, 0, 0, 9] 5 (r1316 P)
    (prepend_row 35 [3, 0, 0, 0, 0, 0, 0, 0, 0, 9] 4 (r1398 P)
    (prepend_row (-35) [4, 0, 0, 0, 0, 0, 0, 0, 0, 9] 3 (r1435 P)
    (prepend_row 21 [5, 0, 0, 0, 0, 0, 0, 0, 0, 9] 2 (r1455 P)
    (prepend_row (-7) [6, 0, 0, 0, 0, 0, 0, 0, 0, 9] 1 (r1468 P)
    (prepend_row 1 [7, 0, 0, 0, 0, 0, 0, 0, 0, 9] 0 (r1476 P)
    (done_row P)))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 9] 7) t
  exact u

private theorem r1484 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 10] 5
    ⟨18, 7470, 1068360,
    -41560, 59728125, -2782770,
    1284136294, 18960, -49968004,
    800492, 8031458512⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 10] 5 (r1080 P)
    (prepend_row 5 [2, 0, 0, 0, 0, 0, 0, 0, 0, 10] 4 (r1318 P)
    (prepend_row (-10) [3, 0, 0, 0, 0, 0, 0, 0, 0, 10] 3 (r1400 P)
    (prepend_row 10 [4, 0, 0, 0, 0, 0, 0, 0, 0, 10] 2 (r1437 P)
    (prepend_row (-5) [5, 0, 0, 0, 0, 0, 0, 0, 0, 10] 1 (r1457 P)
    (prepend_row 1 [6, 0, 0, 0, 0, 0, 0, 0, 0, 10] 0 (r1469 P)
    (done_row P)))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 10] 5) t
  exact u

private theorem r1485 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 10] 6
    ⟨631, 129375, 13021345,
    -754965, 563467350, -34878525,
    10031397831, 358095, -488628882,
    10359696, 54303919279⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 9] 6 (r1078 P)
    (prepend_row 6 [1, 0, 0, 0, 0, 0, 0, 0, 0, 10] 5 (r1484 P)
    (prepend_row (-15) [2, 0, 0, 0, 0, 0, 0, 0, 0, 10] 4 (r1318 P)
    (prepend_row 20 [3, 0, 0, 0, 0, 0, 0, 0, 0, 10] 3 (r1400 P)
    (prepend_row (-15) [4, 0, 0, 0, 0, 0, 0, 0, 0, 10] 2 (r1437 P)
    (prepend_row 6 [5, 0, 0, 0, 0, 0, 0, 0, 0, 10] 1 (r1457 P)
    (prepend_row (-1) [6, 0, 0, 0, 0, 0, 0, 0, 0, 10] 0 (r1469 P)
    (done_row P))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 10] 6) t
  exact u

private theorem r1486 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 11] 4
    ⟨0, 17, 5488,
    -96, 543984, -14868,
    19024376, 45, -472486,
    4448, 189922516⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 11] 4 (r1082 P)
    (prepend_row 4 [2, 0, 0, 0, 0, 0, 0, 0, 0, 11] 3 (r1320 P)
    (prepend_row (-6) [3, 0, 0, 0, 0, 0, 0, 0, 0, 11] 2 (r1402 P)
    (prepend_row 4 [4, 0, 0, 0, 0, 0, 0, 0, 0, 11] 1 (r1439 P)
    (prepend_row (-1) [5, 0, 0, 0, 0, 0, 0, 0, 0, 11] 0 (r1458 P)
    (done_row P))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 11] 4) t
  exact u

private theorem r1487 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 11] 5
    ⟨1, 485, 82330,
    -2865, 5616235, -229465,
    152480917, 1395, -5055057,
    70836, 1264798164⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 10] 5 (r1080 P)
    (prepend_row 5 [1, 0, 0, 0, 0, 0, 0, 0, 0, 11] 4 (r1486 P)
    (prepend_row (-10) [2, 0, 0, 0, 0, 0, 0, 0, 0, 11] 3 (r1320 P)
    (prepend_row 10 [3, 0, 0, 0, 0, 0, 0, 0, 0, 11] 2 (r1402 P)
    (prepend_row (-5) [4, 0, 0, 0, 0, 0, 0, 0, 0, 11] 1 (r1439 P)
    (prepend_row 1 [5, 0, 0, 0, 0, 0, 0, 0, 0, 11] 0 (r1458 P)
    (done_row P)))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 11] 5) t
  exact u

private theorem r1488 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 12] 3
    ⟨0, 0, 16,
    0, 3672, -45,
    228452, 0, -3308,
    14, 3726940⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 12] 3 (r1084 P)
    (prepend_row 3 [2, 0, 0, 0, 0, 0, 0, 0, 0, 12] 2 (r1322 P)
    (prepend_row (-3) [3, 0, 0, 0, 0, 0, 0, 0, 0, 12] 1 (r1404 P)
    (prepend_row 1 [4, 0, 0, 0, 0, 0, 0, 0, 0, 12] 0 (r1440 P)
    (done_row P)))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 12] 3) t
  exact u

private theorem r1489 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 12] 4
    ⟨0, 1, 378,
    -6, 44784, -1094,
    1922676, 3, -41797,
    351, 24430644⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 11] 4 (r1082 P)
    (prepend_row 4 [1, 0, 0, 0, 0, 0, 0, 0, 0, 12] 3 (r1488 P)
    (prepend_row (-6) [2, 0, 0, 0, 0, 0, 0, 0, 0, 12] 2 (r1322 P)
    (prepend_row 4 [3, 0, 0, 0, 0, 0, 0, 0, 0, 12] 1 (r1404 P)
    (prepend_row (-1) [4, 0, 0, 0, 0, 0, 0, 0, 0, 12] 0 (r1440 P)
    (done_row P))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 12] 4) t
  exact u

private theorem r1490 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 13] 2
    ⟨0, 0, 0,
    0, 15, 0,
    2168, 0, -14,
    0, 63196⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 13] 2 (r1086 P)
    (prepend_row 2 [2, 0, 0, 0, 0, 0, 0, 0, 0, 13] 1 (r1324 P)
    (prepend_row (-1) [3, 0, 0, 0, 0, 0, 0, 0, 0, 13] 0 (r1405 P)
    (done_row P))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 13] 2) t
  exact u

private theorem r1491 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 13] 3
    ⟨0, 0, 1,
    0, 270, -3,
    20196, 0, -261,
    1, 407526⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 12] 3 (r1084 P)
    (prepend_row 3 [1, 0, 0, 0, 0, 0, 0, 0, 0, 13] 2 (r1490 P)
    (prepend_row (-3) [2, 0, 0, 0, 0, 0, 0, 0, 0, 13] 1 (r1324 P)
    (prepend_row 1 [3, 0, 0, 0, 0, 0, 0, 0, 0, 13] 0 (r1405 P)
    (done_row P)))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 13] 3) t
  exact u

private theorem r1492 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 14] 1
    ⟨0, 0, 0,
    0, 0, 0,
    14, 0, 0,
    0, 952⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 14] 1 (r1088 P)
    (prepend_row 1 [2, 0, 0, 0, 0, 0, 0, 0, 0, 14] 0 (r1325 P)
    (done_row P)))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 14] 1) t
  exact u

private theorem r1493 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 14] 2
    ⟨0, 0, 0,
    0, 1, 0,
    171, 0, -1,
    0, 6036⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 13] 2 (r1086 P)
    (prepend_row 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 14] 1 (r1492 P)
    (prepend_row (-1) [2, 0, 0, 0, 0, 0, 0, 0, 0, 14] 0 (r1325 P)
    (done_row P))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 14] 2) t
  exact u

private theorem r1494 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 1, 15] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 13⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 15] 0 (r1089 P)
    (done_row P))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 15] 0) t
  exact u

private theorem r1495 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 15] 1
    ⟨0, 0, 0,
    0, 0, 0,
    1, 0, 0,
    0, 81⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 14] 1 (r1088 P)
    (prepend_row 1 [1, 0, 0, 0, 0, 0, 0, 0, 0, 15] 0 (r1494 P)
    (done_row P)))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 15] 1) t
  exact u

private theorem r1496 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 16] 0
    ⟨0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 1⟩ := by
  have t := (prepend_row 1 [0, 0, 0, 0, 0, 0, 0, 0, 15] 0 (r1089 P)
    (done_row P))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 16] 0) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
private theorem r1497 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 15
    ⟨539165531632706856878, -5777324105299712661150, 5094848905188397494230,
    12164157362732522868630, -2405795392072124593590, -10485017666290473753720,
    579307366389526206300, -2788606874303415910290, 1604837294547304482000,
    1096439346006082191750, -55390907179376609641⟩ := by
  have t := (prepend_row 13 [0, 0, 0, 0, 0, 0, 0, 0, 0] 15 (r1091 P)
    (prepend_row 15 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] 14 (r1327 P)
    (prepend_row (-105) [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] 13 (r1407 P)
    (prepend_row 455 [4, 0, 0, 0, 0, 0, 0, 0, 0, 0] 12 (r1442 P)
    (prepend_row (-1365) [5, 0, 0, 0, 0, 0, 0, 0, 0, 0] 11 (r1460 P)
    (prepend_row 3003 [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] 10 (r1471 P)
    (prepend_row (-5005) [7, 0, 0, 0, 0, 0, 0, 0, 0, 0] 9 (r1478 P)
    (prepend_row 6435 [8, 0, 0, 0, 0, 0, 0, 0, 0, 0] 8 (r1481 P)
    (prepend_row (-6435) [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] 7 (r1483 P)
    (prepend_row 5005 [10, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 (r1485 P)
    (prepend_row (-3003) [11, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 (r1487 P)
    (prepend_row 1365 [12, 0, 0, 0, 0, 0, 0, 0, 0, 0] 4 (r1489 P)
    (prepend_row (-455) [13, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3 (r1491 P)
    (prepend_row 105 [14, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2 (r1493 P)
    (prepend_row (-15) [15, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 (r1495 P)
    (prepend_row 1 [16, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 (r1496 P)
    (done_row P)))))))))))))))))
  have u := assemble (dilaton_row P [0, 0, 0, 0, 0, 0, 0, 0, 0] 15) t
  exact u

set_option maxHeartbeats 1200000 in
-- Check all eleven integer coefficients of this long insertion sum by reduction.
theorem r1498 : Row P [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 16
    ⟨5925822248801749378448, -65102022077350258156520, 58603832467111237233760,
    140895515910328675073760, -28241477358703978530720, -124308073439404800874880,
    6949633478931981736096, -33303390509696062129920, 19480606876390189160420,
    13344977779439813199980, -680756642587250162711⟩ := by
  have t := (prepend_row 16 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] 15 (r1497 P)
    (prepend_row (-120) [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] 14 (r1327 P)
    (prepend_row 560 [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] 13 (r1407 P)
    (prepend_row (-1820) [4, 0, 0, 0, 0, 0, 0, 0, 0, 0] 12 (r1442 P)
    (prepend_row 4368 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0] 11 (r1460 P)
    (prepend_row (-8008) [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] 10 (r1471 P)
    (prepend_row 11440 [7, 0, 0, 0, 0, 0, 0, 0, 0, 0] 9 (r1478 P)
    (prepend_row (-12870) [8, 0, 0, 0, 0, 0, 0, 0, 0, 0] 8 (r1481 P)
    (prepend_row 11440 [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] 7 (r1483 P)
    (prepend_row (-8008) [10, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 (r1485 P)
    (prepend_row 4368 [11, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 (r1487 P)
    (prepend_row (-1820) [12, 0, 0, 0, 0, 0, 0, 0, 0, 0] 4 (r1489 P)
    (prepend_row 560 [13, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3 (r1491 P)
    (prepend_row (-120) [14, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2 (r1493 P)
    (prepend_row 16 [15, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 (r1495 P)
    (prepend_row (-1) [16, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 (r1496 P)
    (done_row P)))))))))))))))))
  have u := assemble (string_row P [0, 0, 0, 0, 0, 0, 0, 0, 0] 16) t
  exact u

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
