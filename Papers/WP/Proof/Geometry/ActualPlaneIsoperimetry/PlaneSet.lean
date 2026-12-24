import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.DensityLimit
import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.BoundaryNorm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped ContDiff UpperHalfPlane ENNReal
namespace WP.V5.Stage1.PlaneArea
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PositiveBuffer

/-- OWN hyperbolic plane isoperimetry for the literal Borel region, using
actual compact C-infinity tests, true density DCT, and the previously
approved compact-coordinate GG input. Local Euclidean finiteness is
required only on compact subsets INSIDE H, exactly as in the real buffer. -/
theorem finite_area_plane_set_le_frontier_hausdorff_one
    (S:Set ℍ) (hS:MeasurableSet S) (hfinite:(volume:Measure ℍ) S≠⊤)
    (hfront:∀T:Set ℂ,IsCompact T→T⊆{w:ℂ|0<w.im}→
      (Measure.hausdorffMeasure 1:Measure ℂ)
        (frontier (UpperHalfPlane.coe '' S)∩T)≠⊤):
    (volume:Measure ℍ) S≤(Measure.hausdorffMeasure 1:Measure ℍ) (frontier S):=by
  let E:Set ℂ:=UpperHalfPlane.coe '' S
  have hE:MeasurableSet E:=UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS
  have hbound (n:ℕ):
      ENNReal.ofReal |∫w in E,planeCutoff n w/w.im^2-
        fderiv ℝ (planeCutoff n) w Complex.I/w.im|≤
      (Measure.hausdorffMeasure 1:Measure ℍ) (frontier S):=by
    obtain ⟨_hd,hi,hgg⟩:=actual_cusp_compact_calibration_local E hE hfront
      (n+1:ℝ) (n+1:ℝ) (by positivity) (by positivity)
    exact (ENNReal.ofReal_le_ofReal hgg).trans (planeCutoff_boundary_integral_le S n hi)
  have hpos:0≤∫w in E,1/w.im^2:=integral_nonneg (fun _=>by positivity)
  have ht:Tendsto (fun n:ℕ=>ENNReal.ofReal |∫w in E,planeCutoff n w/w.im^2-
      fderiv ℝ (planeCutoff n) w Complex.I/w.im|) atTop
      (𝓝 (ENNReal.ofReal (∫w in E,1/w.im^2))):=by
    have ht0:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (plane_divergence_integral_tendsto S hS hfinite).abs
    change Tendsto (fun n:ℕ=>ENNReal.ofReal |∫w in E,planeCutoff n w/w.im^2-
      fderiv ℝ (planeCutoff n) w Complex.I/w.im|) atTop
      (𝓝 (ENNReal.ofReal |∫w in E,1/w.im^2|)) at ht0
    simpa only [abs_of_nonneg hpos] using ht0
  rw [hyperbolic_area_eq_ofReal_coordinate_integral S hfinite]
  exact le_of_tendsto ht (Eventually.of_forall hbound)

end WP.V5.Stage1.PlaneArea
