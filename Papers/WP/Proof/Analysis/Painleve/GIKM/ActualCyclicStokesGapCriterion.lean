import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualGlobalStokesConnection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameMonodromy

/-! The two neighboring Stokes jumps read exact normalized column gaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevActual

open Complex Filter Matrix PainleveLowerActual
open scoped Topology

/-- The literal Stokes multiplier is constant over the regular domain of the same solution. -/
theorem actualCyclicStokesMultiplier_eq_of_regular (j : ℤ) {x y : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hy : y ∈ actualKapaevRegularSet 0) :
    actualCyclicStokesMultiplier j x = actualCyclicStokesMultiplier j y := by
  have h (z : ℂ) (hz : z ∈ actualKapaevRegularSet 0) :
      kapaevRotation (-j) * z ∈ actualKapaevRegularSet j := by
    apply (actualKapaevRegularSet_rotation_iff j _).mpr
    rwa [← mul_assoc, kapaevRotation_mul_neg, one_mul]
  unfold actualCyclicStokesMultiplier
  rw [actualLowerConnectionEntry_eq_of_regular (h x hx) (h y hy)]

private theorem actual_zero_jump_lower (x : ℂ) :
    actualCyclicStokesJump 0 x = lowerStokes (actualCyclicStokesMultiplier 0 x) := by
  rcases actualCyclicStokesJump_triangular 0 x with h | h
  · exact h.2
  · norm_num [kapaevPhaseSign_eq] at h

private theorem actual_negativeOne_jump_upper (x : ℂ) :
    actualCyclicStokesJump (-1) x = upperStokes (actualCyclicStokesMultiplier (-1) x) := by
  rcases actualCyclicStokesJump_triangular (-1) x with h | h
  · norm_num [kapaevPhaseSign_eq] at h
  · exact h.2

/-- The normalized first-column gap on the actual zero-index Stokes ray is its multiplier. -/
theorem actualCyclicStokesMultiplier_zero_eq_normalized_gap {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (z : ℂ) (A : Mat2) (i : Fin 2)
    (hi : (A * actualCyclicUpperFrame 1 x z) i 1 ≠ 0) :
    ((A * actualCyclicUpperFrame 0 x z) i 0 - (A * actualCyclicUpperFrame 1 x z) i 0) /
      (A * actualCyclicUpperFrame 1 x z) i 1 = actualCyclicStokesMultiplier 0 x := by
  have h := actualCyclicUpperFrame_eq_next_mul_jump 0 hx z
  rw [actual_zero_jump_lower, zero_add] at h
  rw [h, ← mul_assoc]
  let s := actualCyclicStokesMultiplier 0 x
  let B := A * actualCyclicUpperFrame 1 x z
  change ((B * lowerStokes s) i 0 - B i 0) / B i 1 = s
  have hiB : B i 1 ≠ 0 := hi
  simp [lowerStokes, Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel_left₀, hiB]

/-- The normalized second-column gap on the neighboring original ray is its multiplier. -/
theorem actualCyclicStokesMultiplier_negativeOne_eq_normalized_gap {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (z : ℂ) (A : Mat2) (i : Fin 2)
    (hi : (A * actualCyclicUpperFrame 0 x z) i 0 ≠ 0) :
    ((A * actualCyclicUpperFrame (-1) x z) i 1 - (A * actualCyclicUpperFrame 0 x z) i 1) /
      (A * actualCyclicUpperFrame 0 x z) i 0 = actualCyclicStokesMultiplier (-1) x := by
  have h := actualCyclicUpperFrame_eq_next_mul_jump (-1) hx z
  rw [actual_negativeOne_jump_upper, neg_add_cancel] at h
  rw [h, ← mul_assoc]
  let s := actualCyclicStokesMultiplier (-1) x
  let B := A * actualCyclicUpperFrame 0 x z
  change ((B * upperStokes s) i 1 - B i 1) / B i 0 = s
  have hiB : B i 0 ≠ 0 := hi
  simp [upperStokes, Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel_left₀, hiB]

/-- A vanishing normalized gap along regular deformation parameters forces the original first jump. -/
theorem actualCyclicStokesJump_zero_of_normalized_gap {T : Type*} {l : Filter T} [NeBot l]
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (X Z : T → ℂ) (A : T → Mat2) (i : Fin 2)
    (hX : ∀ᶠ t in l, X t ∈ actualKapaevRegularSet 0)
    (hi : ∀ᶠ t in l, (A t * actualCyclicUpperFrame 1 (X t) (Z t)) i 1 ≠ 0)
    (hGap : Tendsto (fun t =>
      ((A t * actualCyclicUpperFrame 0 (X t) (Z t)) i 0 -
        (A t * actualCyclicUpperFrame 1 (X t) (Z t)) i 0) /
          (A t * actualCyclicUpperFrame 1 (X t) (Z t)) i 1) l (𝓝 0)) :
    actualCyclicStokesJump 0 x = 1 := by
  have hL : Tendsto (fun _ : T => actualCyclicStokesMultiplier 0 x) l (𝓝 0) := by
    apply hGap.congr'
    filter_upwards [hX, hi] with t ht hz
    exact (actualCyclicStokesMultiplier_zero_eq_normalized_gap ht _ _ _ hz).trans
      (actualCyclicStokesMultiplier_eq_of_regular 0 ht hx)
  rw [actual_zero_jump_lower, tendsto_nhds_unique tendsto_const_nhds hL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerStokes]

/-- A vanishing normalized gap along regular deformation parameters forces the neighboring jump. -/
theorem actualCyclicStokesJump_negativeOne_of_normalized_gap {T : Type*} {l : Filter T} [NeBot l]
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (X Z : T → ℂ) (A : T → Mat2) (i : Fin 2)
    (hX : ∀ᶠ t in l, X t ∈ actualKapaevRegularSet 0)
    (hi : ∀ᶠ t in l, (A t * actualCyclicUpperFrame 0 (X t) (Z t)) i 0 ≠ 0)
    (hGap : Tendsto (fun t =>
      ((A t * actualCyclicUpperFrame (-1) (X t) (Z t)) i 1 -
        (A t * actualCyclicUpperFrame 0 (X t) (Z t)) i 1) /
          (A t * actualCyclicUpperFrame 0 (X t) (Z t)) i 0) l (𝓝 0)) :
    actualCyclicStokesJump (-1) x = 1 := by
  have hL : Tendsto (fun _ : T => actualCyclicStokesMultiplier (-1) x) l (𝓝 0) := by
    apply hGap.congr'
    filter_upwards [hX, hi] with t ht hz
    exact (actualCyclicStokesMultiplier_negativeOne_eq_normalized_gap ht _ _ _ hz).trans
      (actualCyclicStokesMultiplier_eq_of_regular (-1) ht hx)
  rw [actual_negativeOne_jump_upper, tendsto_nhds_unique tendsto_const_nhds hL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes]

end WP.Analysis.PainleveKapaevActual
