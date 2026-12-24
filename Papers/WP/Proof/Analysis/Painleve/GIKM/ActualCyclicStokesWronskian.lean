import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicStokesGapCriterion

/-! The two actual Stokes multipliers are exact Wronskians of the changing columns. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Filter Matrix
open scoped Topology

/-- The first-column Wronskian of the original adjacent upper frames is the first multiplier. -/
theorem actualCyclicStokesMultiplier_zero_eq_wronskian {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (z : ℂ) (A : Mat2) (hA : A.det = 1) :
    let L := A * actualCyclicUpperFrame 0 x z
    let R := A * actualCyclicUpperFrame 1 x z
    L 0 0 * R 1 0 - L 1 0 * R 0 0 = actualCyclicStokesMultiplier 0 x := by
  let L := A * actualCyclicUpperFrame 0 x z
  let R := A * actualCyclicUpperFrame 1 x z
  let s := actualCyclicStokesMultiplier 0 x
  have hJump : actualCyclicStokesJump 0 x = lowerStokes s := by
    rcases actualCyclicStokesJump_triangular 0 x with h | h
    · exact h.2
    · norm_num [kapaevPhaseSign_eq] at h
  have hLR : L = R * lowerStokes s := by
    unfold L R
    rw [actualCyclicUpperFrame_eq_next_mul_jump 0 hx z, hJump, zero_add, mul_assoc]
  have hDet : R.det = -1 := by
    dsimp only [R]
    rw [Matrix.det_mul, hA, one_mul]
    exact (actualCyclicFrames_det 1 x z).1
  dsimp only
  change L 0 0 * R 1 0 - L 1 0 * R 0 0 = s
  rw [hLR]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, lowerStokes, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, mul_one]
  rw [Matrix.det_fin_two] at hDet
  linear_combination -s * hDet

/-- The second-column Wronskian on the neighboring ray is the negative of its original multiplier. -/
theorem actualCyclicStokesMultiplier_negativeOne_eq_wronskian {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (z : ℂ) (A : Mat2) (hA : A.det = 1) :
    let L := A * actualCyclicUpperFrame (-1) x z
    let R := A * actualCyclicUpperFrame 0 x z
    L 0 1 * R 1 1 - L 1 1 * R 0 1 = -actualCyclicStokesMultiplier (-1) x := by
  let L := A * actualCyclicUpperFrame (-1) x z
  let R := A * actualCyclicUpperFrame 0 x z
  let s := actualCyclicStokesMultiplier (-1) x
  have hJump : actualCyclicStokesJump (-1) x = upperStokes s := by
    rcases actualCyclicStokesJump_triangular (-1) x with h | h
    · norm_num [kapaevPhaseSign_eq] at h
    · exact h.2
  have hLR : L = R * upperStokes s := by
    unfold L R
    rw [actualCyclicUpperFrame_eq_next_mul_jump (-1) hx z, hJump, neg_add_cancel, mul_assoc]
  have hDet : R.det = -1 := by
    dsimp only [R]
    rw [Matrix.det_mul, hA, one_mul]
    exact (actualCyclicFrames_det 0 x z).1
  dsimp only
  change L 0 1 * R 1 1 - L 1 1 * R 0 1 = -s
  rw [hLR]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, upperStokes, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, mul_one]
  rw [Matrix.det_fin_two] at hDet
  linear_combination s * hDet

/-- Recessivity of both changing first columns forces the original first identity jump. -/
theorem actualCyclicStokesJump_zero_of_recessive_columns {T : Type*} {l : Filter T} [NeBot l]
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (X Z : T → ℂ) (A : T → Mat2)
    (hX : ∀ᶠ t in l, X t ∈ actualKapaevRegularSet 0) (hA : ∀ᶠ t in l, (A t).det = 1)
    (hL : ∀ i, Tendsto (fun t => (A t * actualCyclicUpperFrame 0 (X t) (Z t)) i 0) l (𝓝 0))
    (hR : ∀ i, Tendsto (fun t => (A t * actualCyclicUpperFrame 1 (X t) (Z t)) i 0) l (𝓝 0)) :
    actualCyclicStokesJump 0 x = 1 := by
  have hW := ((hL 0).mul (hR 1)).sub ((hL 1).mul (hR 0))
  simp only [zero_mul, sub_self] at hW
  have hS : Tendsto (fun _ : T => actualCyclicStokesMultiplier 0 x) l (𝓝 0) := by
    apply hW.congr'
    filter_upwards [hX, hA] with t ht hAt
    exact (actualCyclicStokesMultiplier_zero_eq_wronskian ht _ _ hAt).trans
      (actualCyclicStokesMultiplier_eq_of_regular 0 ht hx)
  have hZero := tendsto_nhds_unique tendsto_const_nhds hS
  rcases actualCyclicStokesJump_triangular 0 x with h | h
  · have hj : actualCyclicStokesJump 0 x = lowerStokes (actualCyclicStokesMultiplier 0 x) := h.2
    rw [hj, hZero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerStokes]
  · norm_num [kapaevPhaseSign_eq] at h

/-- Recessivity of both changing second columns forces the neighboring identity jump. -/
theorem actualCyclicStokesJump_negativeOne_of_recessive_columns {T : Type*} {l : Filter T} [NeBot l]
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (X Z : T → ℂ) (A : T → Mat2)
    (hX : ∀ᶠ t in l, X t ∈ actualKapaevRegularSet 0) (hA : ∀ᶠ t in l, (A t).det = 1)
    (hL : ∀ i, Tendsto (fun t => (A t * actualCyclicUpperFrame (-1) (X t) (Z t)) i 1) l (𝓝 0))
    (hR : ∀ i, Tendsto (fun t => (A t * actualCyclicUpperFrame 0 (X t) (Z t)) i 1) l (𝓝 0)) :
    actualCyclicStokesJump (-1) x = 1 := by
  have hW := ((hL 0).mul (hR 1)).sub ((hL 1).mul (hR 0))
  simp only [zero_mul, sub_self] at hW
  have hS : Tendsto (fun _ : T => -actualCyclicStokesMultiplier (-1) x) l (𝓝 0) := by
    apply hW.congr'
    filter_upwards [hX, hA] with t ht hAt
    exact (actualCyclicStokesMultiplier_negativeOne_eq_wronskian ht _ _ hAt).trans
      (congrArg Neg.neg (actualCyclicStokesMultiplier_eq_of_regular (-1) ht hx))
  have hZero := neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hS)
  rcases actualCyclicStokesJump_triangular (-1) x with h | h
  · norm_num [kapaevPhaseSign_eq] at h
  · have hj : actualCyclicStokesJump (-1) x = upperStokes (actualCyclicStokesMultiplier (-1) x) := h.2
    rw [hj, hZero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperStokes]

end WP.Analysis.PainleveKapaevActual
