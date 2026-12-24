import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalFrameJumps
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualGlobalStokesConnection

/-! The original physical spectral frames and jumps for every indexed family member. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix PainleveInfinityActual PainleveLowerActual PainleveVerticalActual

private lemma kapaevQuarterRotation_mul_neg (k : ℤ) :
    kapaevQuarterRotation k * kapaevQuarterRotation (-k) = 1 := by
  rw [kapaevQuarterRotation, kapaevQuarterRotation, ← exp_add, ← exp_zero]
  congr 1
  unfold kapaevSpectralAngle
  push_cast
  ring

private lemma kapaevPhaseSign_neg (k : ℤ) : kapaevPhaseSign (-k) = kapaevPhaseSign k := by
  rw [kapaevPhaseSign_eq, _root_.zpow_neg, ← kapaevPhaseSign_eq]
  rcases kapaevEigenvectorRotation_cases k with h | h <;> simp [h.1]

private lemma kapaevEigenvectorRotation_neg (k : ℤ) :
    kapaevEigenvectorRotation (-k) = kapaevEigenvectorRotation k := by
  unfold kapaevEigenvectorRotation
  rw [kapaevPhaseSign_neg]

private lemma rotateEntireFrame_neg_cancel (k : ℤ) (F : ℂ → Mat2) (z : ℂ) :
    rotateActualEntireFrame k (rotateActualEntireFrame (-k) F) z = F z := by
  let η := kapaevRotation k
  let ηi := kapaevRotation (-k)
  let c := kapaevQuarterRotation k / η
  let ci := kapaevQuarterRotation (-k) / ηi
  let D := kapaevRotationFrame k
  let Di := kapaevRotationFrame (-k)
  let J := kapaevEigenvectorRotation k
  let Ji := kapaevEigenvectorRotation (-k)
  have hc : c * ci = 1 := by
    rw [show c * ci = (kapaevQuarterRotation k * kapaevQuarterRotation (-k)) / (η * ηi) from
      div_mul_div_comm _ _ _ _, kapaevQuarterRotation_mul_neg, kapaevRotation_mul_neg, div_one]
  have hη : ηi ^ 3 * (η ^ 3 * z) = z := by
    have h : ηi * η = 1 := by rw [mul_comm]; exact kapaevRotation_mul_neg k
    rw [← mul_assoc, ← mul_pow, h, one_pow, one_mul]
  have hD : D * Di = 1 := kapaevRotationFrame_mul_neg k
  have hJ : Ji * J = 1 := by
    change kapaevEigenvectorRotation (-k) * kapaevEigenvectorRotation k = 1
    rw [kapaevEigenvectorRotation_neg, kapaevEigenvectorRotation_sq]
  change c • (D * (ci • (Di * F (ηi ^ 3 * (η ^ 3 * z)) * Ji)) * J) = _
  rw [hη, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc, one_smul]
  calc
    _ = (D * Di) * F z * (Ji * J) := by simp only [mul_assoc]
    _ = _ := by rw [hD, hJ, mul_one, one_mul]

private lemma rotateEntireFrame_right_constant (k : ℤ) (F : ℂ → Mat2) (A : Mat2) (z : ℂ) :
    rotateActualEntireFrame k (fun t => F t * A) z =
      rotateActualEntireFrame k F z * (kapaevEigenvectorRotation k * A * kapaevEigenvectorRotation k) := by
  unfold rotateActualEntireFrame
  rw [Matrix.smul_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (kapaevEigenvectorRotation k) (kapaevEigenvectorRotation k),
    kapaevEigenvectorRotation_sq, one_mul]

/-- The ray indexed relative to the given original family member, in its own spectral plane. -/
def actualIndexedUpperFrame (k j : ℤ) (x : ℂ) : ℂ → Mat2 :=
  rotateActualEntireFrame k (actualCyclicUpperFrame (j + k) (kapaevRotation k * x))

def actualIndexedStokesJump (k j : ℤ) (x : ℂ) : Mat2 :=
  kapaevEigenvectorRotation k * actualCyclicStokesJump (j + k) (kapaevRotation k * x) *
    kapaevEigenvectorRotation k

theorem actualIndexedUpperFrame_zero (k : ℤ) (x z : ℂ) :
    actualIndexedUpperFrame k 0 x z = actualEntireMatrix k x z := by
  unfold actualIndexedUpperFrame
  have h : kapaevRotation (-k) * kapaevRotation k = 1 := by
    rw [mul_comm, kapaevRotation_mul_neg]
  rw [zero_add, actualCyclicUpperFrame, ← mul_assoc (kapaevRotation (-k)) (kapaevRotation k),
    h, one_mul]
  exact rotateEntireFrame_neg_cancel k (actualEntireMatrix k x) z

theorem actualIndexedUpperFrame_eq_next_mul_jump (k j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (z : ℂ) :
    actualIndexedUpperFrame k j x z = actualIndexedUpperFrame k (j + 1) x z * actualIndexedStokesJump k j x := by
  have hR := (actualKapaevRegularSet_rotation_iff k x).mp hx
  unfold actualIndexedUpperFrame actualIndexedStokesJump
  have hF : actualCyclicUpperFrame (j + k) (kapaevRotation k * x) =
      fun z => actualCyclicUpperFrame (j + k + 1) (kapaevRotation k * x) z *
        actualCyclicStokesJump (j + k) (kapaevRotation k * x) :=
    funext (actualCyclicUpperFrame_eq_next_mul_jump (j + k) hR)
  rw [hF, rotateEntireFrame_right_constant, show j + k + 1 = j + 1 + k by omega]

theorem actualCyclicStokesJump_eq_of_regular (j : ℤ) {x y : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hy : y ∈ actualKapaevRegularSet 0) :
    actualCyclicStokesJump j x = actualCyclicStokesJump j y := by
  unfold actualCyclicStokesJump
  rw [actualLowerConnectionEntry_eq_of_regular (actualKapaevRegularSet_inverse_rotation hx j)
    (actualKapaevRegularSet_inverse_rotation hy j)]

private lemma kapaevEigenvectorRotation_zero : kapaevEigenvectorRotation 0 = 1 := by
  rcases kapaevEigenvectorRotation_cases 0 with h | h
  · exact h.2
  · rw [kapaevPhaseSign_eq, zpow_zero] at h
    norm_num at h

theorem actualIndexedStokesJump_zero_family (j : ℤ) (x : ℂ) :
    actualIndexedStokesJump 0 j x = actualCyclicStokesJump j x := by
  simp [actualIndexedStokesJump, kapaevRotation, kapaevEigenvectorRotation_zero]

set_option maxHeartbeats 800000 in
/-- Two adjacent zero transitions give the exact pair of physical saddle multipliers. -/
theorem actualOrderedIndexedStokes_of_two_zeros {x y : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hy₀ : y ∈ actualKapaevRegularSet 0)
    (hyRight : y ∈ actualKapaevRegularSet (-1))
    (hz₀ : actualCyclicStokesJump 0 x = 1) (hz₁ : actualCyclicStokesJump (-1) x = 1) :
    actualIndexedStokesJump 0 0 y = 1 ∧ actualIndexedStokesJump 0 1 y = upperStokes I ∧
      actualIndexedStokesJump (-1) 0 y = 1 ∧ actualIndexedStokesJump (-1) 1 y = 1 := by
  have hy := (actualKapaevRegularSet_rotation_iff (-1) y).mp hyRight
  have hzY₀ := (actualCyclicStokesJump_eq_of_regular 0 hy₀ hx).trans hz₀
  have hzY₁ := (actualCyclicStokesJump_eq_of_regular (-1) hy₀ hx).trans hz₁
  obtain ⟨_, hm, hu, _⟩ := actualCyclicPhysicalStokesFactors hy₀ hzY₀
  have hσ : actualPhysicalSaddleMultiplier y = I := by
    have h := congrArg (fun M : Mat2 => M 0 1) (hu.symm.trans hzY₁)
    have h0 : I - actualPhysicalSaddleMultiplier y = 0 := by simpa [upperStokes] using h
    exact (sub_eq_zero.mp h0).symm
  have hq : ∀ j : ℤ, actualCyclicStokesJump j x = 1 → actualIndexedStokesJump (-1) (j + 1) y = 1 := by
    intro j hj
    unfold actualIndexedStokesJump
    rw [show j + 1 + (-1) = j by omega, actualCyclicStokesJump_eq_of_regular j hy hx, hj, mul_one,
      kapaevEigenvectorRotation_sq]
  refine ⟨(actualIndexedStokesJump_zero_family 0 y).trans hzY₀,
    (actualIndexedStokesJump_zero_family 1 y).trans (hm.trans (congrArg upperStokes hσ)), ?_, ?_⟩
  · simpa only [show (-1 : ℤ) + 1 = 0 by decide] using hq (-1) hz₁
  · simpa only [zero_add] using hq 0 hz₀

end WP.Analysis.PainleveKapaevActual
