import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualTruncatedStokesProduct

/-! The original entire spectral frames on either side of the deformed contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix PainleveInfinityActual PainleveLowerActual

private lemma upper_product (a b : ℂ) : upperStokes a * upperStokes b = upperStokes (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma upper_zero : upperStokes 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes]

private lemma truncatedLowerProduct (a b c : ℂ)
    (h : lowerStokes a * upperStokes b * lowerStokes c = I • sigma1) : a = I ∧ b = I ∧ c = I := by
  have hb := congrArg (fun M : Mat2 => M 0 1) h
  have ha := congrArg (fun M : Mat2 => M 1 1) h
  have hc := congrArg (fun M : Mat2 => M 0 0) h
  simp [lowerStokes, upperStokes, Matrix.mul_apply, Fin.sum_univ_two, sigma1] at hb ha hc
  subst b
  constructor
  · apply (mul_right_cancel₀ I_ne_zero)
    rw [I_mul_I]
    linear_combination ha
  · refine ⟨rfl, ?_⟩
    apply (mul_right_cancel₀ I_ne_zero)
    rw [I_mul_I]
    linear_combination hc

/-- The original lower-saddle Stokes multiplier, in the downward physical orientation. -/
def actualPhysicalSaddleMultiplier (x : ℂ) : ℂ :=
  -actualLowerConnectionEntry 1 (kapaevRotation (-1) * x)

private lemma actualCyclicStokesJump_even {j : ℤ} (x : ℂ) (h : kapaevPhaseSign (-j) = 1) :
    actualCyclicStokesJump j x = lowerStokes (-actualLowerConnectionEntry j (kapaevRotation (-j) * x)) := by
  rcases actualCyclicStokesJump_triangular j x with hL | hU
  · exact hL.2
  · have hbad := h.symm.trans hU.1
    norm_num at hbad

private lemma actualCyclicStokesJump_odd {j : ℤ} (x : ℂ) (h : kapaevPhaseSign (-j) = -1) :
    actualCyclicStokesJump j x = upperStokes (-actualLowerConnectionEntry j (kapaevRotation (-j) * x)) := by
  rcases actualCyclicStokesJump_triangular j x with hL | hU
  · have hbad := hL.1.symm.trans h
    norm_num at hbad
  · exact hU.2

theorem actualCyclicPhysicalStokesFactors {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) :
    actualCyclicStokesJump 2 x = lowerStokes I ∧
    actualCyclicStokesJump 1 x = upperStokes (actualPhysicalSaddleMultiplier x) ∧
    actualCyclicStokesJump (-1) x = upperStokes (I - actualPhysicalSaddleMultiplier x) ∧
    actualCyclicStokesJump (-2) x = lowerStokes I := by
  let a := -actualLowerConnectionEntry 2 (kapaevRotation (-2) * x)
  let b := actualPhysicalSaddleMultiplier x
  let c := -actualLowerConnectionEntry (-1) (kapaevRotation 1 * x)
  let d := -actualLowerConnectionEntry (-2) (kapaevRotation 2 * x)
  have hA : actualCyclicStokesJump 2 x = lowerStokes a :=
    actualCyclicStokesJump_even x (by rw [kapaevPhaseSign_eq]; norm_num)
  have hB : actualCyclicStokesJump 1 x = upperStokes b :=
    actualCyclicStokesJump_odd x (by rw [kapaevPhaseSign_eq]; norm_num)
  have hC : actualCyclicStokesJump (-1) x = upperStokes c :=
    actualCyclicStokesJump_odd x (by rw [kapaevPhaseSign_eq]; norm_num)
  have hD : actualCyclicStokesJump (-2) x = lowerStokes d :=
    actualCyclicStokesJump_even x (by rw [kapaevPhaseSign_eq]; norm_num)
  have hp := actualCyclicStokesJump_five_product 3 hx
  change actualCyclicStokesJump 2 x * actualCyclicStokesJump 1 x * actualCyclicStokesJump 0 x *
    actualCyclicStokesJump (-1) x * actualCyclicStokesJump (-2) x = _ at hp
  rw [hA, hB, hZero, hC, hD, mul_one, mul_assoc (lowerStokes a), upper_product] at hp
  obtain ⟨ha, hb, hd⟩ := truncatedLowerProduct a (b + c) d hp
  have hc : c = I - b := eq_sub_of_add_eq (by simpa only [add_comm] using hb)
  exact ⟨hA.trans (congrArg lowerStokes ha), hB, hC.trans (congrArg upperStokes hc),
    hD.trans (congrArg lowerStokes hd)⟩

/-- The original entire frames match the physical jumps with the literal split at the saddle. -/
theorem actualCyclicPhysicalFrameJumps {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (z : ℂ) :
    let F (j : ℤ) := actualCyclicUpperFrame j x z
    let σ := actualPhysicalSaddleMultiplier x
    F 0 = F (-1) * upperStokes (σ - I) ∧
    F 0 = F 2 * upperStokes σ ∧
    F (-1) = F 2 * upperStokes I ∧
    F (-2) = F (-1) * lowerStokes I ∧
    F 2 = F 3 * lowerStokes I ∧
    F 3 = F (-2) * ((-I) • sigma1) := by
  let F (j : ℤ) := actualCyclicUpperFrame j x z
  let σ := actualPhysicalSaddleMultiplier x
  change F 0 = F (-1) * upperStokes (σ - I) ∧ F 0 = F 2 * upperStokes σ ∧
    F (-1) = F 2 * upperStokes I ∧ F (-2) = F (-1) * lowerStokes I ∧
    F 2 = F 3 * lowerStokes I ∧ F 3 = F (-2) * ((-I) • sigma1)
  obtain ⟨hL, hA, hB, hU⟩ := actualCyclicPhysicalStokesFactors hx hZero
  have hStep (j : ℤ) : F j = F (j + 1) * actualCyclicStokesJump j x :=
    actualCyclicUpperFrame_eq_next_mul_jump j hx z
  have h0 : F 0 = F 1 := by simpa only [zero_add, hZero, mul_one] using hStep 0
  have hBottom : F 0 = F 2 * upperStokes σ := by
    rw [h0]
    simpa only [show (1 : ℤ) + 1 = 2 by decide, hA] using hStep 1
  have hTop : F (-1) = F 0 * upperStokes (I - σ) := by
    simpa only [show (-1 : ℤ) + 1 = 0 by decide, hB] using hStep (-1)
  refine ⟨?_, hBottom, ?_, ?_, ?_, ?_⟩
  · rw [hTop, mul_assoc, upper_product, show I - σ + (σ - I) = 0 by ring, upper_zero, mul_one]
  · rw [hTop, hBottom, mul_assoc, upper_product, show σ + (I - σ) = I by ring]
  · simpa only [show (-2 : ℤ) + 1 = -1 by decide, hU] using hStep (-2)
  · simpa only [show (2 : ℤ) + 1 = 3 by decide, hL] using hStep 2
  · have hTurn : F (-2) = F 3 * (I • sigma1) := actualCyclicUpperFrame_previous_turn 3 hx z
    have hInv : (I • sigma1) * ((-I) • sigma1) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two, I_mul_I]
    rw [hTurn, mul_assoc, hInv, mul_one]

end WP.Analysis.PainleveKapaevActual
