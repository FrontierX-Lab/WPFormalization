import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCauchyAnalytic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! A common dense off-contour set in the original physical spectral plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Metric Set
open scoped Topology

private def upperSupportLine (a : ℝ) : Set ℂ := {z | Real.sqrt 3 * (z.re + 2 * a) + z.im = 0}
private def lowerSupportLine (a : ℝ) : Set ℂ := {z | Real.sqrt 3 * (z.re + 2 * a) - z.im = 0}
private def realSupportLine : Set ℂ := {z | z.im = 0}

/-- This open set avoids the actual saddle, the three supporting lines, and the matching circle. -/
def actualDividedOffSupport (a ρ : ℝ) : Set ℂ :=
  (range (saddleContour a) ∪ realSupportLine ∪ upperSupportLine a ∪ lowerSupportLine a ∪
    sphere (-2 * (a : ℂ)) (a * ρ))ᶜ

private theorem dense_compl_of_shift {S : Set ℂ} {v : ℂ} (hv : ‖v‖ = 1)
    (hShift : ∀ z ∈ S, ∀ r : ℝ, 0 < r → z + (r : ℂ) * v ∉ S) : Dense Sᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hzS := interior_subset hz
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hzB : z + ((r / 2 : ℝ) : ℂ) * v ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hv, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact (hShift z hzS (r / 2) (half_pos hr)) (interior_subset (hBall hzB))

private theorem dense_compl_saddle_range {a : ℝ} (ha : 0 < a) :
    Dense (range (saddleContour a))ᶜ := by
  apply dense_compl_of_shift (v := 1) norm_one
  rintro z ⟨q, rfl⟩ r hr ⟨t, hEq⟩
  have him := congrArg Complex.im hEq
  simp only [mul_one, add_im, ofReal_im, add_zero] at him
  have ht := (saddleContour_im_strictAnti ha).injective him
  subst t
  have hRe := congrArg Complex.re hEq
  simp only [mul_one, add_re, ofReal_re] at hRe
  linarith

private theorem dense_compl_realSupportLine : Dense realSupportLineᶜ := by
  apply dense_compl_of_shift (v := I) norm_I
  intro z hz r hr hShift
  change z.im = 0 at hz
  change (z + (r : ℂ) * I).im = 0 at hShift
  simp [add_im, mul_im, hz] at hShift
  linarith

private theorem dense_compl_upperSupportLine (a : ℝ) : Dense (upperSupportLine a)ᶜ := by
  apply dense_compl_of_shift (v := 1) norm_one
  intro z hz r hr hShift
  change Real.sqrt 3 * (z.re + 2 * a) + z.im = 0 at hz
  change Real.sqrt 3 * ((z + (r : ℂ) * 1).re + 2 * a) + (z + (r : ℂ) * 1).im = 0 at hShift
  simp only [mul_one, add_re, add_im, ofReal_re, ofReal_im, add_zero] at hShift
  nlinarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hr]

private theorem dense_compl_lowerSupportLine (a : ℝ) : Dense (lowerSupportLine a)ᶜ := by
  apply dense_compl_of_shift (v := 1) norm_one
  intro z hz r hr hShift
  change Real.sqrt 3 * (z.re + 2 * a) - z.im = 0 at hz
  change Real.sqrt 3 * ((z + (r : ℂ) * 1).re + 2 * a) - (z + (r : ℂ) * 1).im = 0 at hShift
  simp only [mul_one, add_re, add_im, ofReal_re, ofReal_im, add_zero] at hShift
  nlinarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hr]

private theorem isClosed_upperSupportLine (a : ℝ) : IsClosed (upperSupportLine a) := by
  unfold upperSupportLine
  apply isClosed_eq _ continuous_const
  fun_prop

private theorem isClosed_lowerSupportLine (a : ℝ) : IsClosed (lowerSupportLine a) := by
  unfold lowerSupportLine
  apply isClosed_eq _ continuous_const
  fun_prop

private theorem isClosed_realSupportLine : IsClosed realSupportLine :=
  isClosed_eq continuous_im continuous_const

theorem isOpen_actualDividedOffSupport {a ρ : ℝ} (ha : 0 < a) :
    IsOpen (actualDividedOffSupport a ρ) :=
  (((((saddleContour_isClosed_range ha).union isClosed_realSupportLine).union
    (isClosed_upperSupportLine a)).union (isClosed_lowerSupportLine a)).union
    isClosed_sphere).isOpen_compl

theorem dense_actualDividedOffSupport {a ρ : ℝ} (ha : 0 < a) :
    Dense (actualDividedOffSupport a ρ) := by
  have hC := interior_eq_empty_iff_dense_compl.mp
    (interior_sphere' (-2 * (a : ℂ)) (a * ρ))
  simp only [actualDividedOffSupport, compl_union]
  exact ((((dense_compl_saddle_range ha).inter_of_isOpen_right dense_compl_realSupportLine
    isClosed_realSupportLine.isOpen_compl).inter_of_isOpen_right (dense_compl_upperSupportLine a)
    (isClosed_upperSupportLine a).isOpen_compl).inter_of_isOpen_right (dense_compl_lowerSupportLine a)
    (isClosed_lowerSupportLine a).isOpen_compl).inter_of_isOpen_right hC isClosed_sphere.isOpen_compl

theorem actualDividedOffSupport_off_spectral {a ρ : ℝ} {z : ℂ}
    (hz : z ∈ actualDividedOffSupport a ρ) : z ∉ kapaevDeformedSpectralContour a := by
  rintro (((hs | hr) | hu) | hl)
  · exact hz (Or.inl (Or.inl (Or.inl (Or.inl hs))))
  · exact hz (Or.inl (Or.inl (Or.inl (Or.inr hr.1))))
  · exact hz (Or.inl (Or.inl (Or.inr hu.2)))
  · exact hz (Or.inl (Or.inr hl.2))

theorem actualDividedOffSupport_off_saddle {a ρ : ℝ} {z : ℂ}
    (hz : z ∈ actualDividedOffSupport a ρ) : z ∈ saddleOffContour a :=
  fun hs => hz (Or.inl (Or.inl (Or.inl (Or.inl hs))))

theorem actualDividedOffSupport_off_real {a ρ : ℝ} {z : ℂ}
    (hz : z ∈ actualDividedOffSupport a ρ) : z.im ≠ 0 :=
  fun hr => hz (Or.inl (Or.inl (Or.inl (Or.inr hr))))

theorem actualDividedOffSupport_off_circle {a ρ : ℝ} {z : ℂ}
    (hz : z ∈ actualDividedOffSupport a ρ) : z ∉ sphere (-2 * (a : ℂ)) (a * ρ) :=
  fun hc => hz (Or.inr hc)

theorem actualDividedOffSupport_off_exterior {a ρ : ℝ} {z : ℂ}
    (hz : z ∈ actualDividedOffSupport a ρ) (upper : Bool) :
    z ∉ actualDividedExteriorSupport a ρ upper := by
  rw [actualDividedExteriorSupport_eq_image]
  rintro ⟨t, _, rfl⟩
  have hRay := actualExteriorHolomorphicChart_real a t upper
  cases upper
  · apply hz
    refine Or.inl (Or.inr ?_)
    change Real.sqrt 3 * ((actualExteriorHolomorphicChart a false (t : ℂ)).re + 2 * a) -
      (actualExteriorHolomorphicChart a false (t : ℂ)).im = 0
    rw [hRay]
    simp [kapaevPhysicalLowerRay]
    ring
  · apply hz
    refine Or.inl (Or.inl (Or.inr ?_))
    change Real.sqrt 3 * ((actualExteriorHolomorphicChart a true (t : ℂ)).re + 2 * a) +
      (actualExteriorHolomorphicChart a true (t : ℂ)).im = 0
    rw [hRay]
    simp [kapaevPhysicalUpperRay]
    ring

private theorem complex_volume_zero_of_ae_countable_horizontal {K : Set ℂ}
    (hK : MeasurableSet K)
    (hSlice : ∀ᵐ y : ℝ ∂(volume : Measure ℝ),
      {x : ℝ | Complex.measurableEquivRealProd.symm (x, y) ∈ K}.Countable) :
    (volume : Measure ℂ) K = 0 := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.measure_preimage hK.nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) (Complex.measurableEquivRealProd.symm ⁻¹' K) = 0
  rw [Measure.prod_apply_symm (Complex.measurableEquivRealProd.symm.measurable hK)]
  calc
    _ = ∫⁻ (_ : ℝ), 0 := lintegral_congr_ae (hSlice.mono fun y hy => hy.measure_zero _)
    _ = _ := lintegral_zero

private theorem complex_volume_saddle_range_zero {a : ℝ} (ha : 0 < a) :
    (volume : Measure ℂ) (range (saddleContour a)) = 0 := by
  apply complex_volume_zero_of_ae_countable_horizontal (saddleContour_isClosed_range ha).measurableSet
  refine .of_forall fun y => Set.Subsingleton.countable ?_
  intro u hu v hv
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  have hE : s = t := (saddleContour_im_strictAnti ha).injective
    ((congrArg Complex.im hs).trans (congrArg Complex.im ht).symm)
  subst t
  exact congrArg Complex.re (hs.symm.trans ht)

private theorem complex_volume_real_support_zero :
    (volume : Measure ℂ) realSupportLine = 0 := by
  apply complex_volume_zero_of_ae_countable_horizontal isClosed_realSupportLine.measurableSet
  have hY : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), y ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
  filter_upwards [hY] with y hy
  refine Set.Subsingleton.countable fun _ hx _ _ => ?_
  exact (hy hx).elim

private theorem complex_volume_upper_support_zero (a : ℝ) :
    (volume : Measure ℂ) (upperSupportLine a) = 0 := by
  apply complex_volume_zero_of_ae_countable_horizontal (isClosed_upperSupportLine a).measurableSet
  refine .of_forall fun y => Set.Subsingleton.countable ?_
  intro u hu v hv
  change Real.sqrt 3 * (u + 2 * a) + y = 0 at hu
  change Real.sqrt 3 * (v + 2 * a) + y = 0 at hv
  have h := mul_left_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    (show Real.sqrt 3 * (u + 2 * a) = Real.sqrt 3 * (v + 2 * a) by linarith)
  linarith

private theorem complex_volume_lower_support_zero (a : ℝ) :
    (volume : Measure ℂ) (lowerSupportLine a) = 0 := by
  apply complex_volume_zero_of_ae_countable_horizontal (isClosed_lowerSupportLine a).measurableSet
  refine .of_forall fun y => Set.Subsingleton.countable ?_
  intro u hu v hv
  change Real.sqrt 3 * (u + 2 * a) - y = 0 at hu
  change Real.sqrt 3 * (v + 2 * a) - y = 0 at hv
  have h := mul_left_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    (show Real.sqrt 3 * (u + 2 * a) = Real.sqrt 3 * (v + 2 * a) by linarith)
  linarith

private theorem complex_volume_matching_circle_zero (a R : ℝ) :
    (volume : Measure ℂ) (sphere (-2 * (a : ℂ)) R) = 0 := by
  apply complex_volume_zero_of_ae_countable_horizontal isClosed_sphere.measurableSet
  refine .of_forall fun y => ?_
  let J := {x : ℝ | measurableEquivRealProd.symm (x, y) ∈ sphere (-2 * (a : ℂ)) R}
  change J.Countable
  by_cases hJ : J.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hJ
    have hN (x : ℝ) (hx : x ∈ J) : (x + 2 * a) ^ 2 + y ^ 2 = R ^ 2 := by
      change measurableEquivRealProd.symm (x, y) ∈ sphere (-2 * (a : ℂ)) R at hx
      rw [mem_sphere, dist_eq_norm] at hx
      have he := congrArg (fun u : ℝ => u ^ 2) hx
      rw [← Complex.normSq_eq_norm_sq] at he
      norm_num [Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im] at he
      nlinarith only [he]
    refine ((finite_singleton (-x₀ - 4 * a)).insert x₀).countable.mono ?_
    intro x hx
    have hp : (x - x₀) * (x + x₀ + 4 * a) = 0 := by nlinarith only [hN x hx, hN x₀ hx₀]
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (mem_singleton_iff.mpr (by linarith))
  · rw [Set.not_nonempty_iff_eq_empty.mp hJ]
    exact countable_empty

/-- The literal original off-contour set has full planar measure. -/
theorem ae_mem_actualDividedOffSupport {a ρ : ℝ} (ha : 0 < a) :
    ∀ᵐ z : ℂ ∂(volume : Measure ℂ), z ∈ actualDividedOffSupport a ρ := by
  rw [ae_iff]
  simp only [actualDividedOffSupport, notMem_compl_iff]
  change (volume : Measure ℂ)
    (range (saddleContour a) ∪ realSupportLine ∪ upperSupportLine a ∪ lowerSupportLine a ∪
      sphere (-2 * (a : ℂ)) (a * ρ)) = 0
  simp only [measure_union_null_iff, complex_volume_saddle_range_zero ha,
    complex_volume_real_support_zero, complex_volume_upper_support_zero,
    complex_volume_lower_support_zero, complex_volume_matching_circle_zero, and_self]

end WP.Analysis.PainleveKapaevSaddleActual
