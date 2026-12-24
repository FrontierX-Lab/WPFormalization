import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalFrameJumps
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModelBoundaryJump

/-! The actual original Stokes sectors after moving their boundaries to the physical contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveKapaevActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

private def shiftedUpperLine (a : ℝ) (z : ℂ) : ℝ := Real.sqrt 3 * (z.re + 2 * a) + z.im
private def shiftedLowerLine (a : ℝ) (z : ℂ) : ℝ := Real.sqrt 3 * (z.re + 2 * a) - z.im

/-- Five components of the complement, ordered counterclockwise from the right of the saddle. -/
def kapaevDeformedSpectralSector (a : ℝ) : Fin 5 → Set ℂ :=
  ![saddlePlusSide a,
    saddleMinusSide a ∩ {z | 0 < z.im ∧ 0 < shiftedUpperLine a z},
    saddleMinusSide a ∩ {z | 0 < z.im ∧ shiftedUpperLine a z < 0},
    saddleMinusSide a ∩ {z | z.im < 0 ∧ shiftedLowerLine a z < 0},
    saddleMinusSide a ∩ {z | z.im < 0 ∧ 0 < shiftedLowerLine a z}]

/-- The saddle, the two shifted Airy rays, the left cut, and the real segment up to the saddle. -/
def kapaevDeformedSpectralContour (a : ℝ) : Set ℂ :=
  range (saddleContour a) ∪ {z | z.im = 0 ∧ z.re ≤ a} ∪
    {z | 0 ≤ z.im ∧ shiftedUpperLine a z = 0} ∪
    {z | z.im ≤ 0 ∧ shiftedLowerLine a z = 0}

theorem isOpen_kapaevDeformedSpectralSector {a : ℝ} (ha : 0 < a) (j : Fin 5) :
    IsOpen (kapaevDeformedSpectralSector a j) := by
  have hP := (saddleSides_isOpen ha).1
  have hM := (saddleSides_isOpen ha).2
  have hU : Continuous (shiftedUpperLine a) := by unfold shiftedUpperLine; fun_prop
  have hL : Continuous (shiftedLowerLine a) := by unfold shiftedLowerLine; fun_prop
  have hI := continuous_im
  fin_cases j
  · exact hP
  · exact hM.inter ((isOpen_lt continuous_const hI).inter (isOpen_lt continuous_const hU))
  · exact hM.inter ((isOpen_lt continuous_const hI).inter (isOpen_lt hU continuous_const))
  · exact hM.inter ((isOpen_lt hI continuous_const).inter (isOpen_lt hL continuous_const))
  · exact hM.inter ((isOpen_lt hI continuous_const).inter (isOpen_lt continuous_const hL))

private lemma kapaevDeformedSpectralSector_mem_minus {a : ℝ} {j : Fin 5} {z : ℂ} (hj : j ≠ 0)
    (hz : z ∈ kapaevDeformedSpectralSector a j) : z ∈ saddleMinusSide a := by
  fin_cases j
  · exact (hj rfl).elim
  all_goals exact hz.1

theorem kapaevDeformedSpectralSector_index_unique {a : ℝ} (ha : 0 < a) {z : ℂ} {i j : Fin 5}
    (hi : z ∈ kapaevDeformedSpectralSector a i) (hj : z ∈ kapaevDeformedSpectralSector a j) : i = j := by
  by_cases hi0 : i = 0
  · subst i
    by_contra hj0
    have hPlus : z ∈ saddlePlusSide a := hi
    exact (Set.disjoint_left.mp (saddleSides_partition ha).2 hPlus
      (kapaevDeformedSpectralSector_mem_minus (Ne.symm hj0) hj))
  by_cases hj0 : j = 0
  · subst j
    have hPlus : z ∈ saddlePlusSide a := hj
    exact ((Set.disjoint_left.mp (saddleSides_partition ha).2 hPlus
      (kapaevDeformedSpectralSector_mem_minus hi0 hi))).elim
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.reduceFinMk, kapaevDeformedSpectralSector, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_inter_iff, Set.mem_ofPred_eq] at *
  all_goals first | rfl | contradiction | linarith only [hi.2.1, hj.2.1] | linarith only [hi.2.2, hj.2.2]

private lemma saddleMinusSide_re_lt_of_im_zero {a : ℝ} {z : ℂ} (hz : z ∈ saddleMinusSide a)
    (hIm : z.im = 0) : z.re < a := by
  have h0 := saddleContour_zero a
  have h := hz 0 (by rw [h0, ofReal_im, hIm])
  simpa only [h0, ofReal_re] using h

theorem exists_kapaevDeformedSpectralSector_of_offContour {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ kapaevDeformedSpectralContour a) : ∃ j, z ∈ kapaevDeformedSpectralSector a j := by
  have hOff : z ∈ saddleOffContour a := fun hn => hz (Or.inl (Or.inl (Or.inl hn)))
  have hSides : z ∈ saddlePlusSide a ∪ saddleMinusSide a := by
    rw [(saddleSides_partition ha).1]
    exact hOff
  rcases hSides with hP | hM
  · exact ⟨0, hP⟩
  rcases lt_trichotomy 0 z.im with hp | h0 | hn
  · have hU : shiftedUpperLine a z ≠ 0 := fun hU => hz (Or.inl (Or.inr ⟨hp.le, hU⟩))
    rcases lt_or_gt_of_ne hU with hU | hU
    · exact ⟨2, hM, hp, hU⟩
    · exact ⟨1, hM, hp, hU⟩
  · exact (hz (Or.inl (Or.inl (Or.inr ⟨h0.symm, (saddleMinusSide_re_lt_of_im_zero hM h0.symm).le⟩)))).elim
  · have hL : shiftedLowerLine a z ≠ 0 := fun hL => hz (Or.inr ⟨hn.le, hL⟩)
    rcases lt_or_gt_of_ne hL with hL | hL
    · exact ⟨3, hM, hn, hL⟩
    · exact ⟨4, hM, hn, hL⟩

def kapaevDeformedFrameIndex : Fin 5 → ℤ := ![0, -1, -2, 3, 2]

/-- The original entire frames on the open components determined by the deformed contour. -/
def actualDeformedSpectralFrame (a : ℝ) (x z : ℂ) : Mat2 := by
  classical
  exact if hz : ∃ j, z ∈ kapaevDeformedSpectralSector a j then
    actualCyclicUpperFrame (kapaevDeformedFrameIndex (Classical.choose hz)) x z else 0

theorem actualDeformedSpectralFrame_eq {a : ℝ} (ha : 0 < a) (x : ℂ) {z : ℂ} {j : Fin 5}
    (hz : z ∈ kapaevDeformedSpectralSector a j) :
    actualDeformedSpectralFrame a x z = actualCyclicUpperFrame (kapaevDeformedFrameIndex j) x z := by
  let h : ∃ i, z ∈ kapaevDeformedSpectralSector a i := ⟨j, hz⟩
  unfold actualDeformedSpectralFrame
  rw [dite_eq_left h, kapaevDeformedSpectralSector_index_unique ha (Classical.choose_spec h) hz]

theorem actualDeformedSpectralFrame_hasDerivAt {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {z : ℂ} (hz : z ∉ kapaevDeformedSpectralContour a) :
    HasDerivAt (actualDeformedSpectralFrame a x) (actualLaxA 0 z x * actualDeformedSpectralFrame a x z) z := by
  obtain ⟨j, hj⟩ := exists_kapaevDeformedSpectralSector_of_offContour ha hz
  rw [actualDeformedSpectralFrame_eq ha x hj]
  apply (actualCyclicUpperFrame_hasDerivAt (kapaevDeformedFrameIndex j) hx z).congr_of_eventuallyEq
  filter_upwards [(isOpen_kapaevDeformedSpectralSector ha j).mem_nhds hj] with w hw
  exact actualDeformedSpectralFrame_eq ha x hw

lemma saddleContour_re_le_height {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (saddleContour a q).re ≤ a + |(saddleContour a q).im| / 2 := by
  have hd : saddleD q ≤ 1 + 2 * q ^ 2 := by
    unfold saddleD
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_nonneg (q ^ 2), sq_nonneg q]
  have hP : q ^ 2 ≤ saddleP q * |q| := by
    rw [pow_two, ← abs_mul_abs_self q]
    exact mul_le_mul_of_nonneg_right (saddleP_ge_abs q) (abs_nonneg q)
  rw [saddleContour_re, saddleContour_im, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha.le,
    abs_of_nonneg (zero_le_one.trans (saddleP_ge_one q))]
  norm_num
  have hD := mul_le_mul_of_nonneg_left hd ha.le
  have hQ := mul_le_mul_of_nonneg_left hP ha.le
  nlinarith only [hD, hQ]

/-- The common spectral ray eventually lies on the right of the original physical saddle. -/
theorem eventually_referenceRay_mem_saddlePlusSide {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, spectralConeRay r (Real.pi / 5) ∈ saddlePlusSide a := by
  let θ := Real.pi / 5
  let c := Real.cos θ - Real.sin θ / 2
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ' : θ < Real.pi / 4 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  have hi : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos])
  have hSc : Real.sin θ ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith only [hθ, Real.pi_pos])
      (by linarith only [hθ'])
  have hc : 0 < c := by dsimp only [c]; linarith only [hp, hSc]
  filter_upwards [eventually_gt_atTop (a / c), eventually_ge_atTop (0 : ℝ)] with r hr hr₀
  let z := spectralConeRay r θ
  have hRe : z.re = r * Real.cos θ := by
    simp [z, spectralConeRay, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hIm : z.im = r * Real.sin θ := by
    simp [z, spectralConeRay, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  intro q hq
  have hA := (div_lt_iff₀ hc).mp hr
  have hBound := saddleContour_re_le_height ha q
  rw [hq, hIm, abs_of_nonneg (mul_nonneg hr₀ hi)] at hBound
  rw [hRe]
  dsimp only [c] at hA
  linarith only [hBound, hA]

theorem eventually_actualDeformedSpectralFrame_referenceRay_eq {a : ℝ} (ha : 0 < a) (x : ℂ) :
    ∀ᶠ r : ℝ in atTop,
      actualDeformedSpectralFrame a x (spectralConeRay r (Real.pi / 5)) =
        actualEntireMatrix 0 x (spectralConeRay r (Real.pi / 5)) := by
  filter_upwards [eventually_referenceRay_mem_saddlePlusSide ha] with r hr
  have h := actualDeformedSpectralFrame_eq ha x (j := 0) hr
  change _ = actualCyclicUpperFrame 0 x (spectralConeRay r (Real.pi / 5)) at h
  apply h.trans
  have hD : kapaevRotationFrame 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kapaevRotationFrame, kapaevRotation]
  have hJ : kapaevEigenvectorRotation 0 = 1 := by
    rcases kapaevEigenvectorRotation_cases 0 with h | h
    · exact h.2
    · rw [kapaevPhaseSign_eq, zpow_zero] at h
      norm_num at h
  unfold actualCyclicUpperFrame
  simp only [neg_zero, rotateActualEntireFrame, hD, hJ, one_mul, mul_one]
  simp [kapaevRotation, kapaevQuarterRotation, kapaevSpectralAngle]

end WP.Analysis.PainleveKapaevSaddleActual
