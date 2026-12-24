import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicActual

/-! Genus-three one-point discrepancies as multiples of the remaining pairing. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

variable (P : PsiTheory)

private theorem oneRow1 : Row P [2, 2, 2, 2, 2] 1 ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 2, 2, 2] 0 (top0 P)
    (done_row P))
  have u := assemble (step_row P [2, 2, 2, 2, 2] 0) t
  exact u

private theorem oneRow2 : Row P [2, 2, 2, 2] 2 ⟨1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 2, 2] 1 (oneRow1 P)
    (prepend_row (-1) [3, 2, 2, 2, 2] 0 (top1 P)
    (done_row P)))
  have u := assemble (step_row P [2, 2, 2, 2] 1) t
  exact u

private theorem oneRow3 : Row P [2, 2, 2, 3] 1 ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 2, 3] 0 (top1 P)
    (done_row P))
  have u := assemble (step_row P [2, 2, 2, 3] 0) t
  exact u

private theorem oneRow4 : Row P [2, 2, 2] 3 ⟨1, -3, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 2] 2 (oneRow2 P)
    (prepend_row (-2) [3, 2, 2, 2] 1 (oneRow3 P)
    (prepend_row 1 [4, 2, 2, 2] 0 (top2 P)
    (done_row P))))
  have u := assemble (step_row P [2, 2, 2] 2) t
  exact u

private theorem oneRow5 : Row P [2, 2, 3] 2 ⟨0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 3] 1 (oneRow3 P)
    (prepend_row (-1) [3, 2, 2, 3] 0 (top3 P)
    (done_row P)))
  have u := assemble (step_row P [2, 2, 3] 1) t
  exact u

private theorem oneRow6 : Row P [2, 2, 4] 1 ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2, 4] 0 (top2 P)
    (done_row P))
  have u := assemble (step_row P [2, 2, 4] 0) t
  exact u

private theorem oneRow7 : Row P [2, 2] 4 ⟨1, -6, 4, 3, -1, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 2] 3 (oneRow4 P)
    (prepend_row (-3) [3, 2, 2] 2 (oneRow5 P)
    (prepend_row 3 [4, 2, 2] 1 (oneRow6 P)
    (prepend_row (-1) [5, 2, 2] 0 (top4 P)
    (done_row P)))))
  have u := assemble (step_row P [2, 2] 3) t
  exact u

private theorem oneRow8 : Row P [2, 3, 3] 1 ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 3, 3] 0 (top3 P)
    (done_row P))
  have u := assemble (step_row P [2, 3, 3] 0) t
  exact u

private theorem oneRow9 : Row P [2, 3] 3 ⟨0, 1, 0, -3, 0, 1, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 3] 2 (oneRow5 P)
    (prepend_row (-2) [3, 2, 3] 1 (oneRow8 P)
    (prepend_row 1 [4, 2, 3] 0 (top5 P)
    (done_row P))))
  have u := assemble (step_row P [2, 3] 2) t
  exact u

private theorem oneRow10 : Row P [2, 4] 2 ⟨0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 4] 1 (oneRow6 P)
    (prepend_row (-1) [3, 2, 4] 0 (top5 P)
    (done_row P)))
  have u := assemble (step_row P [2, 4] 1) t
  exact u

private theorem oneRow11 : Row P [2, 5] 1 ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2, 5] 0 (top4 P)
    (done_row P))
  have u := assemble (step_row P [2, 5] 0) t
  exact u

private theorem oneRow12 : Row P [2] 5 ⟨1, -10, 10, 15, -5, -10, 1, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 2] 4 (oneRow7 P)
    (prepend_row (-4) [3, 2] 3 (oneRow9 P)
    (prepend_row 6 [4, 2] 2 (oneRow10 P)
    (prepend_row (-4) [5, 2] 1 (oneRow11 P)
    (prepend_row 1 [6, 2] 0 (top6 P)
    (done_row P))))))
  have u := assemble (step_row P [2] 4) t
  exact u

private theorem oneRow13 : Row P [3, 3] 2 ⟨0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 3, 3] 1 (oneRow8 P)
    (prepend_row (-1) [3, 3, 3] 0 (top7 P)
    (done_row P)))
  have u := assemble (step_row P [3, 3] 1) t
  exact u

private theorem oneRow14 : Row P [3, 4] 1 ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 3, 4] 0 (top5 P)
    (done_row P))
  have u := assemble (step_row P [3, 4] 0) t
  exact u

private theorem oneRow15 : Row P [3] 4 ⟨0, 1, 0, -6, 0, 4, 0, 3, -1, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 3] 3 (oneRow9 P)
    (prepend_row (-3) [3, 3] 2 (oneRow13 P)
    (prepend_row 3 [4, 3] 1 (oneRow14 P)
    (prepend_row (-1) [5, 3] 0 (top8 P)
    (done_row P)))))
  have u := assemble (step_row P [3] 3) t
  exact u

private theorem oneRow16 : Row P [4] 3 ⟨0, 0, 1, 0, 0, -3, 0, 0, 0, 1, 0⟩ := by
  have t := (prepend_row 1 [2, 4] 2 (oneRow10 P)
    (prepend_row (-2) [3, 4] 1 (oneRow14 P)
    (prepend_row 1 [4, 4] 0 (top9 P)
    (done_row P))))
  have u := assemble (step_row P [4] 2) t
  exact u

private theorem oneRow17 : Row P [5] 2 ⟨0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 5] 1 (oneRow11 P)
    (prepend_row (-1) [3, 5] 0 (top8 P)
    (done_row P)))
  have u := assemble (step_row P [5] 1) t
  exact u

private theorem oneRow18 : Row P [6] 1 ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩ := by
  have t := (prepend_row 1 [2, 6] 0 (top6 P)
    (done_row P))
  have u := assemble (step_row P [6] 0) t
  exact u

private theorem oneRow19 : Row P [] 6 ⟨1, -15, 20, 45, -15, -60, 6, -15, 15, 10, -1⟩ := by
  have t := (prepend_row 1 [2] 5 (oneRow12 P)
    (prepend_row (-5) [3] 4 (oneRow15 P)
    (prepend_row 10 [4] 3 (oneRow16 P)
    (prepend_row (-10) [5] 2 (oneRow17 P)
    (prepend_row 5 [6] 1 (oneRow18 P)
    (prepend_row (-1) [7] 0 (top10 P)
    (done_row P)))))))
  have u := assemble (step_row P [] 5) t
  exact u

private theorem oneRow20 : Row P [1] 6 ⟨10, -135, 160, 360, -105, -420, 36, -105, 90, 60, -5⟩ := by
  have t := (prepend_row 4 [] 6 (oneRow19 P)
    (prepend_row 6 [2] 5 (oneRow12 P)
    (prepend_row (-15) [3] 4 (oneRow15 P)
    (prepend_row 20 [4] 3 (oneRow16 P)
    (prepend_row (-15) [5] 2 (oneRow17 P)
    (prepend_row 6 [6] 1 (oneRow18 P)
    (prepend_row (-1) [7] 0 (top10 P)
    (done_row P))))))))
  have u := assemble (dilaton_row P [] 6) t
  exact u

theorem mixed1 : mixedGap P 3 [1] 6 = -mixedGap P 3 [4, 4] 0 / 144 := by
  have e := oneRow20 P
  obtain ⟨a, b, c, d, f, g, h, j, k, l⟩ := solved P (measured_rows P)
  norm_num [Row, scaled, evaluate, Nat.factorial] at e
  linarith only [e, a, b, c, d, f, g, h, j, k, l]

theorem mixed2 : mixedGap P 3 [2] 5 = -mixedGap P 3 [4, 4] 0 / 24 := by
  have e := oneRow12 P
  obtain ⟨a, b, c, d, f, g, h, j, k, l⟩ := solved P (measured_rows P)
  norm_num [Row, scaled, evaluate, Nat.factorial] at e
  linarith only [e, a, b, c, d, f, g, h, j, k, l]

theorem mixed3 : mixedGap P 3 [3] 4 = -mixedGap P 3 [4, 4] 0 / 8 := by
  have e := oneRow15 P
  obtain ⟨a, b, c, d, f, g, h, j, k, l⟩ := solved P (measured_rows P)
  norm_num [Row, scaled, evaluate, Nat.factorial] at e
  linarith only [e, a, b, c, d, f, g, h, j, k, l]

theorem mixed4 : mixedGap P 3 [4] 3 = -mixedGap P 3 [4, 4] 0 / 6 := by
  have e := oneRow16 P
  obtain ⟨a, b, c, d, f, g, h, j, k, l⟩ := solved P (measured_rows P)
  norm_num [Row, scaled, evaluate, Nat.factorial] at e
  linarith only [e, a, b, c, d, f, g, h, j, k, l]

theorem mixed5 : mixedGap P 3 [5] 2 = 0 := by
  have e := oneRow17 P
  obtain ⟨a, b, c, d, f, g, h, j, k, l⟩ := solved P (measured_rows P)
  norm_num [Row, scaled, evaluate, Nat.factorial] at e
  linarith only [e, a, b, c, d, f, g, h, j, k, l]

theorem mixed6 : mixedGap P 3 [6] 1 = 0 := by
  have e := oneRow18 P
  obtain ⟨a, b, c, d, f, g, h, j, k, l⟩ := solved P (measured_rows P)
  norm_num [Row, scaled, evaluate, Nat.factorial] at e
  linarith only [e, a, b, c, d, f, g, h, j, k, l]

theorem mixed7 : mixedGap P 3 [7] 0 = 0 := by
  exact (solved P (measured_rows P)).2.2.2.2.2.2.2.2.2

theorem mixed_single :
    mixedGap P 3 [1] 6 = -mixedGap P 3 [4, 4] 0 / 144 ∧
    mixedGap P 3 [2] 5 = -mixedGap P 3 [4, 4] 0 / 24 ∧
    mixedGap P 3 [3] 4 = -mixedGap P 3 [4, 4] 0 / 8 ∧
    mixedGap P 3 [4] 3 = -mixedGap P 3 [4, 4] 0 / 6 ∧
    mixedGap P 3 [5] 2 = 0 ∧
    mixedGap P 3 [6] 1 = 0 ∧
    mixedGap P 3 [7] 0 = 0 :=
  ⟨mixed1 P, mixed2 P, mixed3 P, mixed4 P, mixed5 P, mixed6 P, mixed7 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
