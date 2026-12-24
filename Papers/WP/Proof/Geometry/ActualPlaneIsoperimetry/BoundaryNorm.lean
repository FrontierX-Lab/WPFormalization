import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.Cutoffs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped ContDiff UpperHalfPlane ENNReal
namespace WP.V5.Stage1.PlaneArea
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.HyperbolicH1

/-- The actual compact calibration's whole Euclidean boundary mass is
bounded by hyperbolic frontier H1, coefficient ONE. Real-axis accumulation
is retained; the test is genuinely zero there and below. -/
theorem planeCutoff_boundary_lintegral_le (S:Set ℍ) (n:ℕ):
    (∫⁻ w in frontier (UpperHalfPlane.coe '' S),
      ENNReal.ofReal (|planeCutoff n w|/|w.im|)
      ∂(Measure.hausdorffMeasure 1:Measure ℂ))≤
      (Measure.hausdorffMeasure 1:Measure ℍ) (frontier S):=by
  let O:Set ℂ:={w|0<w.im}
  have hO:MeasurableSet O:=isOpen_lt continuous_const Complex.continuous_im |>.measurableSet
  have hp:UpperHalfPlane.coe ⁻¹' O=univ:=by
    ext z
    simp only [mem_preimage,mem_univ,iff_true]
    exact z.im_pos
  have hr:O⊆range UpperHalfPlane.coe:=by
    intro w hw
    exact ⟨⟨w,hw⟩,rfl⟩
  have hfront:O∩frontier (UpperHalfPlane.coe '' S)=UpperHalfPlane.coe '' frontier S:=by
    simpa only [hp,inter_univ,inter_comm] using coordinate_frontier_inter_positive_compact S O hr
  have hzero:(fun w:ℂ=>ENNReal.ofReal (|planeCutoff n w|/|w.im|))=
      O.indicator (fun w:ℂ=>ENNReal.ofReal (|planeCutoff n w|/|w.im|)):=by
    funext w
    by_cases hw:0<w.im
    · simp [O,hw]
    · simp [O,hw,planeCutoff,cuspCutoff]
  rw [hzero,setLIntegral_indicator hO,hfront]
  have hm:MeasurableSet (UpperHalfPlane.coe '' frontier S):=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr isClosed_frontier.measurableSet
  calc
    _=∫⁻w in UpperHalfPlane.coe '' frontier S,
        ENNReal.ofReal (planeCutoff n w)*ENNReal.ofReal (1/w.im)
        ∂(Measure.hausdorffMeasure 1:Measure ℂ):=by
      apply setLIntegral_congr_fun hm
      rintro w ⟨z,hz,rfl⟩
      change ENNReal.ofReal (|planeCutoff n (z:ℂ)|/|(z:ℂ).im|)=_
      rw [abs_of_nonneg (planeCutoff_bounds n _).1,abs_of_pos (show 0 < (z:ℂ).im from z.im_pos),
        div_eq_mul_inv,←one_div,ENNReal.ofReal_mul (planeCutoff_bounds n _).1]
    _≤∫⁻z in frontier S,ENNReal.ofReal (planeCutoff n (z:ℂ))
        ∂(Measure.hausdorffMeasure 1:Measure ℍ):=
      weighted_euclidean_lintegral_le_hyperbolic (frontier S)
        isClosed_frontier.measurableSet _
        (ENNReal.continuous_ofReal.measurable.comp (planeCutoff_contDiff n).continuous.measurable)
    _≤∫⁻_z in frontier S,(1:ℝ≥0∞) ∂(Measure.hausdorffMeasure 1:Measure ℍ):=by
      apply lintegral_mono
      intro z
      exact (ENNReal.ofReal_le_ofReal (planeCutoff_bounds n (z:ℂ)).2).trans_eq (by simp)
    _=(Measure.hausdorffMeasure 1:Measure ℍ) (frontier S):=by simp

/-- Real compact-GG boundary integral compared with the literal H1 mass.
The integrability is supplied by the actual positive-buffer construction. -/
theorem planeCutoff_boundary_integral_le (S:Set ℍ) (n:ℕ)
    (hi:IntegrableOn (fun w:ℂ=>|planeCutoff n w|/|w.im|)
      (frontier (UpperHalfPlane.coe '' S)) (Measure.hausdorffMeasure 1:Measure ℂ)):
    ENNReal.ofReal (∫w in frontier (UpperHalfPlane.coe '' S),
      |planeCutoff n w|/|w.im| ∂(Measure.hausdorffMeasure 1:Measure ℂ))≤
      (Measure.hausdorffMeasure 1:Measure ℍ) (frontier S):=by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _=>by positivity))]
  exact planeCutoff_boundary_lintegral_le S n

end WP.V5.Stage1.PlaneArea
