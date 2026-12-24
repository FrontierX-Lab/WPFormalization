import Papers.WP.Proof.Geometry.ActualCuspCalibration.PeriodicTest
import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.ActualEuclidean

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped ContDiff UpperHalfPlane ENNReal
namespace WP.V5.Stage1.CuspCalibration
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PeriodicPartition
open WP.V5.Stage1.HyperbolicH1

/-- The concrete periodic GG boundary cost is controlled by the WEIGHTED
hyperbolic H1 of the SAME lifted frontier, with coefficient ONE. Neither
its whole unweighted H1 nor its unweighted area is required finite.
Real-axis accumulation is retained and contributes zero for this test. -/
theorem periodicCuspTest_boundary_lintegral_le (S : Set ℍ) (R : ℝ) (hR : 0 < R) :
    (∫⁻ w in frontier (UpperHalfPlane.coe '' S),
      ENNReal.ofReal (|periodicCuspTest R w|/|w.im|)
        ∂(Measure.hausdorffMeasure 1 : Measure ℂ)) ≤
      ∫⁻ z in frontier S, ENNReal.ofReal (periodWeight 1 z.re)
        ∂(Measure.hausdorffMeasure 1 : Measure ℍ) := by
  let O : Set ℂ := {w | 0 < w.im}
  have hO : MeasurableSet O :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hp : UpperHalfPlane.coe ⁻¹' O = univ := by
    ext z
    simp only [mem_preimage, mem_univ, iff_true]
    exact z.im_pos
  have hr : O ⊆ range UpperHalfPlane.coe := by
    intro w hw
    exact ⟨⟨w,hw⟩,rfl⟩
  have hfront : O ∩ frontier (UpperHalfPlane.coe '' S) = UpperHalfPlane.coe '' frontier S := by
    simpa only [hp,inter_univ,inter_comm] using coordinate_frontier_inter_positive_compact S O hr
  have hzero : (fun w : ℂ => ENNReal.ofReal (|periodicCuspTest R w|/|w.im|)) =
      O.indicator (fun w : ℂ => ENNReal.ofReal (|periodicCuspTest R w|/|w.im|)) := by
    funext w
    by_cases hw : 0 < w.im
    · simp [O,hw]
    · simp [O,hw,periodicCuspTest,cuspCutoff]
  rw [hzero,setLIntegral_indicator hO,hfront]
  have hm : MeasurableSet (UpperHalfPlane.coe '' frontier S) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr isClosed_frontier.measurableSet
  calc
    _ = ∫⁻ w in UpperHalfPlane.coe '' frontier S,
        ENNReal.ofReal (periodicCuspTest R w)*ENNReal.ofReal (1/w.im)
          ∂(Measure.hausdorffMeasure 1 : Measure ℂ) := by
      apply setLIntegral_congr_fun hm
      rintro w ⟨z,_hz,rfl⟩
      change ENNReal.ofReal (|periodicCuspTest R (z : ℂ)|/|(z : ℂ).im|) = _
      rw [abs_of_nonneg (periodicCuspTest_bounds R _).1,
        abs_of_pos (show 0 < (z : ℂ).im from z.im_pos), div_eq_mul_inv, ← one_div,
        ENNReal.ofReal_mul (periodicCuspTest_bounds R _).1]
    _ ≤ ∫⁻ z in frontier S, ENNReal.ofReal (periodicCuspTest R (z : ℂ))
          ∂(Measure.hausdorffMeasure 1 : Measure ℍ) :=
      weighted_euclidean_lintegral_le_hyperbolic (frontier S)
        isClosed_frontier.measurableSet _
        ((periodicCuspTest_contDiff R hR).continuous.measurable.ennreal_ofReal)
    _ ≤ _ := lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (periodicCuspTest_bounds R _).2)

/-- Real integral version, retaining exactly the normal integrability
output of the concrete positive-buffer GG theorem. -/
theorem periodicCuspTest_boundary_integral_le (S : Set ℍ) (R : ℝ)
    (hR : 0 < R)
    (hi : IntegrableOn (fun w : ℂ => |periodicCuspTest R w|/|w.im|)
      (frontier (UpperHalfPlane.coe '' S)) (Measure.hausdorffMeasure 1 : Measure ℂ)) :
    ENNReal.ofReal (∫ w in frontier (UpperHalfPlane.coe '' S),
      |periodicCuspTest R w|/|w.im| ∂(Measure.hausdorffMeasure 1 : Measure ℂ)) ≤
      ∫⁻ z in frontier S, ENNReal.ofReal (periodWeight 1 z.re)
        ∂(Measure.hausdorffMeasure 1 : Measure ℍ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => by positivity))]
  exact periodicCuspTest_boundary_lintegral_le S R hR

end WP.V5.Stage1.CuspCalibration
