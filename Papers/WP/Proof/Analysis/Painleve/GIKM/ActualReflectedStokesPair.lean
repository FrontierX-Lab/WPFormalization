import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedFrameReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicStokesGapCriterion

/-! Reflection identifies the two original adjacent multipliers on the connected regular locus. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveKapaevActual PainleveLowerActual PainleveVerticalActual
open scoped Topology ComplexConjugate

private lemma lowerStokes_conj (s : ℂ) : (lowerStokes s).map conj = lowerStokes (conj s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerStokes]

private theorem physical_lower_entries_reflection {x : ℂ}
    (hL : (actualLowerEntireMatrix 0 x 0).map conj = actualEntireMatrix (-1) x 0)
    (hU : (actualEntireMatrix 0 x 0).map conj = actualLowerEntireMatrix (-1) x 0) :
    actualLowerConnectionEntry (-1) x = -conj (actualLowerConnectionEntry 0 x) := by
  let s := actualLowerConnectionEntry 0 x
  let t := actualLowerConnectionEntry (-1) x
  let B := actualEntireMatrix (-1) x 0
  have hRaw (k : ℤ) : actualLowerEntireMatrix k x 0 =
      actualEntireMatrix k x 0 * lowerStokes (actualLowerConnectionEntry k x) := by
    change actualLowerEntireMatrix k x 0 =
      actualEntireMatrix k x 0 * !![1, 0; actualLowerConnectionEntry k x, 1]
    rw [← actualLowerConnection_unipotent]
    exact actualLowerConnection_matches k x 0
  have h := congrArg (fun M : Mat2 => M.map conj) (hRaw 0)
  change (actualLowerEntireMatrix 0 x 0).map conj =
    (actualEntireMatrix 0 x 0 * lowerStokes s).map conj at h
  rw [Matrix.map_mul (f := conj), hL, hU, lowerStokes_conj, hRaw (-1)] at h
  have hProd : B = B * (lowerStokes t * lowerStokes (conj s)) := by
    simpa only [B, t, mul_assoc] using h
  have hInv : (-B.adjugate) * B = 1 := by
    rw [neg_mul, Matrix.adjugate_mul, show B.det = -1 from actualEntireMatrix_det (-1) x 0]
    simp
  have hCancel := congrArg (fun M : Mat2 => (-B.adjugate) * M) hProd
  rw [← mul_assoc, hInv, one_mul] at hCancel
  have hEntry := congrArg (fun M : Mat2 => M 1 0) hCancel
  have hSum : 0 = t + conj s := by
    simpa [lowerStokes, Matrix.mul_apply, Fin.sum_univ_two] using hEntry
  change t = -conj s
  linear_combination -hSum

/-- The neighboring Stokes multipliers are negative conjugates on the regular locus. -/
theorem original_adjacent_stokes_multipliers_reflection {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) :
    actualCyclicStokesMultiplier (-1) x = -conj (actualCyclicStokesMultiplier 0 x) := by
  obtain ⟨a, hFrame, hReg⟩ :=
    (eventually_actualKapaevOrdered_entire_frame_reflection.and
      eventually_actualKapaevOrdered_regular).exists
  let y := kapaevOrderedDeformation a
  let y' := kapaevRotation (-1) * y
  have hy : y ∈ actualKapaevRegularSet 0 := hReg.1
  have hy' : y' ∈ actualKapaevRegularSet 0 :=
    (actualKapaevRegularSet_rotation_iff (-1) y).mp hReg.2
  have hRot : kapaevRotation 1 * y' = y := by
    change kapaevRotation 1 * (kapaevRotation (-1) * y) = y
    rw [← mul_assoc, kapaevRotation_mul_neg 1, one_mul]
  have hL := (hFrame 0).1
  have hU := (hFrame 0).2
  simp only [map_zero] at hL hU
  rw [actualCyclicStokesMultiplier_eq_of_regular (-1) hx hy',
    actualCyclicStokesMultiplier_eq_of_regular 0 hx hy]
  unfold actualCyclicStokesMultiplier
  rw [neg_neg, hRot, neg_zero, show kapaevRotation 0 = 1 by simp [kapaevRotation], one_mul,
    physical_lower_entries_reflection hL hU, map_neg]

private theorem original_jump_eq_one_iff_multiplier_zero (j : ℤ) (x : ℂ) :
    actualCyclicStokesJump j x = 1 ↔ actualCyclicStokesMultiplier j x = 0 := by
  rcases actualCyclicStokesJump_triangular j x with h | h
  · have he : actualCyclicStokesJump j x = lowerStokes (actualCyclicStokesMultiplier j x) := h.2
    rw [he]
    constructor
    · intro ha
      simpa [lowerStokes] using congrArg (fun M : Mat2 => M 1 0) ha
    · intro ha
      rw [ha]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [lowerStokes]
  · have he : actualCyclicStokesJump j x = upperStokes (actualCyclicStokesMultiplier j x) := h.2
    rw [he]
    constructor
    · intro ha
      simpa [upperStokes] using congrArg (fun M : Mat2 => M 0 1) ha
    · intro ha
      rw [ha]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [upperStokes]

/-- One original adjacent identity jump is equivalent to the other. -/
theorem original_adjacent_stokes_jumps_eq_one_iff {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) :
    actualCyclicStokesJump (-1) x = 1 ↔ actualCyclicStokesJump 0 x = 1 := by
  rw [original_jump_eq_one_iff_multiplier_zero, original_jump_eq_one_iff_multiplier_zero,
    original_adjacent_stokes_multipliers_reflection hx, neg_eq_zero, map_eq_zero]

end WP.Analysis.PainleveKapaevSaddleActual
