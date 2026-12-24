import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalFamily
import Papers.WP.Proof.Spectral.Hecke.Group.TwoStripRepresentatives
import Papers.WP.Proof.Geometry.DirichletArea
import Papers.WP.Proof.Geometry.PoincareNearBoundary

/-! The original zero-waist surface is cofinite. The two literal Hecke
strips bound its Dirichlet cell. At the two finite ideal vertices, fixed
Möbius maps send the low part of each strip into a finite-area horostrip. -/

noncomputable section
namespace WP.V5.Spectral.SchulzeExact
open Set MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Pointwise
open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicDirichlet

private def upperStrip : Set ℍ := shiftedHoroballStrip (-2) 4 (1 / 4)

private lemma upperStrip_measurable : MeasurableSet upperStrip :=
  (measurableSet_Ico.preimage continuous_re.measurable).inter
    (isOpen_lt continuous_const continuous_im).measurableSet

private lemma upperStrip_area_ne_top : volume upperStrip ≠ ⊤ := by
  unfold upperStrip
  rw [volume_shiftedHoroballStrip _ _ _ (by norm_num)]
  exact ENNReal.ofReal_ne_top

private def turnAt (a : ℝ) (z : ℍ) : ℍ := heckeInversion • (parabolicA a • z)

private lemma measurePreserving_liftedMobius (g : SL(2, ℝ)) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) volume

private lemma measurePreserving_turnAt (a : ℝ) : MeasurePreserving (turnAt a) volume volume :=
  (measurePreserving_liftedMobius heckeInversion).comp
    (measurePreserving_liftedMobius (parabolicA a))

private lemma inversion_complex (z : ℍ) : ((heckeInversion • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  unfold heckeInversion
  simp [div_eq_mul_inv]

private lemma inversion_to_upperStrip (z : ℍ) (hz : |z.re| ≤ z.im^2)
    (hy : z.im ≤ 1 / 2) : heckeInversion • z ∈ upperStrip := by
  let q := Complex.normSq (z : ℂ)
  have hq : q = z.re^2 + z.im^2 := by
    dsimp only [q,Complex.normSq_apply]
    change z.re * z.re + z.im * z.im = _
    ring
  have hqPos : 0 < q := by rw [hq]; positivity
  have hq₁ : z.im^2 ≤ q := by rw [hq]; linarith only [sq_nonneg z.re]
  have hz₁ : |z.re| ≤ 1 := hz.trans (by nlinarith only [hy,z.im_pos])
  have hxSq : z.re^2 ≤ z.im^2 := by
    have hle : |z.re|^2 ≤ |z.re| := by nlinarith only [mul_nonneg (abs_nonneg z.re) (sub_nonneg.mpr hz₁)]
    exact (by simpa only [sq_abs] using hle : z.re^2 ≤ |z.re|).trans hz
  have hq₂ : q ≤ 2*z.im^2 := by rw [hq]; linarith only [hxSq]
  have hRe : (heckeInversion • z).re = -z.re/q := by
    change (((heckeInversion • z : ℍ) : ℂ).re) = _
    rw [inversion_complex,Complex.neg_re,Complex.inv_re,neg_div]
    rfl
  have hIm : (heckeInversion • z).im = z.im/q := by
    change (((heckeInversion • z : ℍ) : ℂ).im) = _
    rw [inversion_complex,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
    rfl
  have hAbs : |(heckeInversion • z).re| ≤ 1 := by
    rw [hRe,abs_div,abs_neg,abs_of_pos hqPos,div_le_iff₀ hqPos,one_mul]
    exact hz.trans hq₁
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (by linarith only [(abs_le.mp hAbs).1])
  · exact (by linarith only [(abs_le.mp hAbs).2])
  · change (1 / 4 : ℝ) < (heckeInversion • z).im
    rw [hIm,lt_div_iff₀ hqPos]
    nlinarith only [hq₂,hy,z.im_pos,mul_nonneg (sub_nonneg.mpr hy) z.im_pos.le]

private lemma closed_strip_subset_finite_cover :
    closedHeckeStrip 2 ⊆ upperStrip ∪ (turnAt (-1)) ⁻¹' upperStrip ∪ (turnAt 1) ⁻¹' upperStrip := by
  intro z hz
  have hx : |z.re| ≤ 1 := by
    have hh := hz.1
    norm_num at hh
    exact hh
  have hq : 1 ≤ z.re^2 + z.im^2 := hz.2
  by_cases hY : 1 / 2 ≤ z.im
  · left
    left
    exact ⟨⟨by linarith only [(abs_le.mp hx).1],by linarith only [(abs_le.mp hx).2]⟩,
      by linarith only [hY]⟩
  have hc : 1 - |z.re| ≤ z.im^2 := by
    have hh := mul_nonneg (abs_nonneg z.re) (sub_nonneg.mpr hx)
    rw [mul_sub,mul_one,← pow_two,sq_abs] at hh
    linarith only [hq,hh]
  have hturn (a : ℝ) (ha : |z.re + a| = 1 - |z.re|) :
      turnAt a z ∈ upperStrip := by
    have hCo := parabolicA_coe_smul a z
    have hX : (parabolicA a • z).re = z.re + a := by
      simpa only [coe_re,Complex.add_re,Complex.ofReal_re] using congrArg Complex.re hCo
    have hIm : (parabolicA a • z).im = z.im := by
      simpa only [coe_im,Complex.add_im,Complex.ofReal_im,add_zero] using congrArg Complex.im hCo
    exact inversion_to_upperStrip _ (by rwa [hX,ha,hIm]) (by rw [hIm]; exact le_of_not_ge hY)
  by_cases hx₀ : 0 ≤ z.re
  · left
    right
    apply hturn
    rw [abs_of_nonneg hx₀,abs_of_nonpos (by linarith only [(abs_le.mp hx).2] : z.re + -1 ≤ 0)]
    ring
  · right
    apply hturn
    rw [abs_of_neg (lt_of_not_ge hx₀),abs_of_nonneg (by linarith only [(abs_le.mp hx).1] :
      0 ≤ z.re + 1)]
    ring

private lemma closed_strip_area_ne_top : volume (closedHeckeStrip 2) ≠ ⊤ := by
  have hTurn (a : ℝ) : volume (turnAt a ⁻¹' upperStrip) ≠ ⊤ := by
    rw [(measurePreserving_turnAt a).measure_preimage upperStrip_measurable.nullMeasurableSet]
    exact upperStrip_area_ne_top
  have union_ne_top {D E : Set ℍ} (hD : volume D ≠ ⊤) (hE : volume E ≠ ⊤) :
      volume (D ∪ E) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hD,hE⟩) (measure_union_le _ _)
  exact ne_top_of_le_ne_top (union_ne_top (union_ne_top upperStrip_area_ne_top (hTurn (-1))) (hTurn 1))
    (measure_mono closed_strip_subset_finite_cover)

/-- Finite area of the literal endpoint group and the original quotient area. -/
theorem zero_waist_source_area_ne_top :
    let := literalNormalSourceFamily.discrete 0
    let := literalNormalSourceFamily.free 0
    OrbitSurface.area (sourceGroup 0) univ ≠ ⊤ := by
  dsimp only
  let : DiscreteTopology (sourceGroup 0) := literalNormalSourceFamily.discrete 0
  let : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0
  rw [area_univ_eq_volume_dirichletCell (sourceGroup 0) UpperHalfPlane.I]
  have hs : dirichletCell (sourceGroup 0) UpperHalfPlane.I ⊆
      closedHeckeStrip 2 ∪ (fun z : ℍ => heckeInversion • z) ⁻¹' closedHeckeStrip 2 := by
    rw [zero_sourceGroup_eq]
    exact fun z hz => dirichletCell_closedHeckeStrip_or_inversion 2 (by norm_num) z hz
  have hm : MeasurableSet (closedHeckeStrip 2) := by
    apply MeasurableSet.inter
    · exact measurableSet_le continuous_re.measurable.abs measurable_const
    · exact measurableSet_le measurable_const ((continuous_re.pow 2).add (continuous_im.pow 2)).measurable
  have hInv : volume ((fun z : ℍ => heckeInversion • z) ⁻¹' closedHeckeStrip 2) ≠ ⊤ := by
    rw [(measurePreserving_liftedMobius heckeInversion).measure_preimage hm.nullMeasurableSet]
    exact closed_strip_area_ne_top
  exact ne_top_of_le_ne_top
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨closed_strip_area_ne_top,hInv⟩) (measure_union_le _ _))
    (measure_mono hs)

end WP.V5.Spectral.SchulzeExact
