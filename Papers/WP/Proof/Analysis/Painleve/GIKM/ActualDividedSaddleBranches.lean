import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMatchedPhysicalFrame

/-! Actual holomorphic sides and the additive density of the original saddle jump. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set Matrix PainleveKapaevActual
open PainleveVerticalActual PainleveInfinityActual PainleveSpectralConeActual
open scoped Topology Matrix.Norms.Elementwise

/-- The actual divided frame using one outer original entire Lax solution. -/
def actualDividedSaddleBranch (a : ℝ) (x : ℂ) (j : ℤ) (z : ℂ) : Mat2 :=
  upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualCyclicUpperFrame j x z *
    (-Matrix.adjugate (kapaevFiveComponentBareFrame a z))

theorem actualDividedSaddleBranch_analyticAt {a : ℝ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (j : ℤ) {z : ℂ}
    (hz : z + 2 * (a : ℂ) ∈ slitPlane) :
    AnalyticAt ℂ (actualDividedSaddleBranch a x j) z := by
  have hF : Differentiable ℂ (actualCyclicUpperFrame j x) :=
    fun w => (actualCyclicUpperFrame_hasDerivAt j hx w).differentiableAt
  exact analyticAt_mat2_mul
    (analyticAt_mat2_mul analyticAt_const (hF.differentiableOn.analyticOnNhd isOpen_univ z trivial))
    (analyticAt_mat2_adjugate (kapaevFiveComponentBareFrame_analyticAt hz)).neg

private lemma actualDividedSaddleBranch_eq_sector {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (x : ℂ) {z : ℂ} {j : Fin 5} (hj : z ∈ kapaevDeformedSpectralSector a j)
    (hz : a * ρ ≤ ‖z + 2 * (a : ℂ)‖) :
    actualKapaevDeformedCorrection a ρ x z =
      actualDividedSaddleBranch a x (kapaevDeformedFrameIndex j) z := by
  rw [actualKapaevDeformedCorrection, actualDividedSaddleBranch,
    kapaevFiveComponentParametrix_eq_bare hz, actualDeformedSpectralFrame_eq h.positiveScale x hj]

private lemma saddlePoint_outside_matchingCircle {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (q : ℝ) : a * ρ < ‖saddleContour a q + 2 * (a : ℂ)‖ := by
  have hA := h.positiveScale
  have hR := re_le_norm (saddleContour a q + 2 * (a : ℂ))
  have hLo : a ≤ (saddleContour a q).re := saddleContour_re_lower hA q
  have hρ := mul_le_mul_of_nonneg_left h.radiusLeOne hA.le
  simp [Complex.add_re, Complex.mul_re] at hR
  linarith only [hR, hLo, hρ, hA]

/-- The exact original quotient agrees locally with the two whole analytic expressions. -/
theorem eventually_actualDividedSaddleBranch_eq_sides {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (x : ℂ) {q : ℝ} (hq : q ≠ 0) :
    ∀ᶠ z in 𝓝 (saddleContour a q),
      (z ∈ saddlePlusSide a → actualKapaevDeformedCorrection a ρ x z =
        actualDividedSaddleBranch a x 0 z) ∧
      (z ∈ saddleMinusSide a → actualKapaevDeformedCorrection a ρ x z =
        actualDividedSaddleBranch a x (if q < 0 then -1 else 2) z) := by
  let v := saddleContour a q
  have ha := h.positiveScale
  have hRe : 0 < v.re + 2 * a := by
    have hLo : a ≤ v.re := saddleContour_re_lower ha q
    linarith only [hLo, ha]
  have hReFun : Continuous (fun z : ℂ => z.re + 2 * a) := continuous_re.add continuous_const
  have hRFun : Continuous (fun z : ℂ => ‖z + 2 * (a : ℂ)‖) :=
    (continuous_id.add continuous_const).norm
  have hRad := hRFun.continuousAt.eventually_const_lt (saddlePoint_outside_matchingCircle h q)
  have hReal := hReFun.continuousAt.eventually_const_lt hRe
  rcases lt_or_gt_of_ne hq with hNeg | hPos
  · have hIm := (saddleContour_downward ha (neg_pos.mpr hNeg)).2
    rw [neg_neg] at hIm
    filter_upwards [hRad, hReal, continuous_im.continuousAt.eventually_const_lt hIm]
      with z hr hre hi
    refine ⟨fun hp => actualDividedSaddleBranch_eq_sector h x (j := 0) hp hr.le, ?_⟩
    intro hm
    rw [ite_eq_left hNeg]
    apply actualDividedSaddleBranch_eq_sector h x (j := 1) _ hr.le
    exact ⟨hm, hi, add_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hre) hi⟩
  · have hIm := (saddleContour_downward ha hPos).1
    filter_upwards [hRad, hReal, continuous_im.continuousAt.eventually_lt_const hIm]
      with z hr hre hi
    refine ⟨fun hp => actualDividedSaddleBranch_eq_sector h x (j := 0) hp hr.le, ?_⟩
    intro hm
    rw [ite_eq_right hPos.not_gt]
    apply actualDividedSaddleBranch_eq_sector h x (j := 4) _ hr.le
    exact ⟨hm, hi, sub_pos.mpr (hi.trans (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hre))⟩

/-- The exact one-sided limits are the same two holomorphic outer frames. -/
theorem actualDividedSaddleBranch_tendsto_sides {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    {q : ℝ} (hq : q ≠ 0) :
    let z := saddleContour a q
    Tendsto (actualKapaevDeformedCorrection a ρ x) (𝓝[saddlePlusSide a] z)
      (𝓝 (actualDividedSaddleBranch a x 0 z)) ∧
    Tendsto (actualKapaevDeformedCorrection a ρ x) (𝓝[saddleMinusSide a] z)
      (𝓝 (actualDividedSaddleBranch a x (if q < 0 then -1 else 2) z)) := by
  let z := saddleContour a q
  let j : ℤ := if q < 0 then -1 else 2
  have hS := saddleContour_shift_slit h.positiveScale q
  have hE := eventually_actualDividedSaddleBranch_eq_sides h x hq
  have hP : Tendsto (actualDividedSaddleBranch a x 0) (𝓝[saddlePlusSide a] z)
      (𝓝 (actualDividedSaddleBranch a x 0 z)) :=
    (actualDividedSaddleBranch_analyticAt hx 0 hS).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hM : Tendsto (actualDividedSaddleBranch a x j) (𝓝[saddleMinusSide a] z)
      (𝓝 (actualDividedSaddleBranch a x j z)) :=
    (actualDividedSaddleBranch_analyticAt hx j hS).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨hP.congr' ?_, hM.congr' ?_⟩
  · filter_upwards [hE.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hp
    exact (hw.1 hp).symm
  · filter_upwards [hE.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hm
    exact (hw.2 hm).symm

/-- Locally the additive saddle jump is the restriction of an analytic matrix density. -/
theorem actualDividedSaddleJump_analyticDensity {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (q : ℝ) :
    AnalyticAt ℂ (fun z => actualDividedSaddleBranch a x 0 z -
      actualDividedSaddleBranch a x (if q < 0 then -1 else 2) z) (saddleContour a q) := by
  have hS := saddleContour_shift_slit ha q
  exact (actualDividedSaddleBranch_analyticAt hx 0 hS).sub
    (actualDividedSaddleBranch_analyticAt hx _ hS)

end WP.Analysis.PainleveKapaevSaddleActual
