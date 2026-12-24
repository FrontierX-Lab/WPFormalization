import Papers.WP.Proof.Geometry.ActualCylinderCompact.CompactTest
import Papers.WP.Proof.Geometry.ActualCylinderCompact.PositiveRectangle

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CylinderCompact
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.PositiveBuffer

def cylinderField (L R:ℝ) (w:ℂ):ℂ:=cylinderTest L R w • waistField w

theorem cylinderField_support_subset (L R:ℝ):
    Function.support (cylinderField L R)⊆Function.support (cylinderTest L R):=by
  intro w hw
  contrapose! hw
  simp only [Function.mem_support,ne_eq,not_not] at hw ⊢
  simp only [cylinderField,hw,zero_smul]

theorem cylinderField_hasCompactSupport (L R:ℝ) (hL:0<L) (hR:0<R):
    HasCompactSupport (cylinderField L R):=
  (cylinderTest_hasCompactSupport L R hL hR).mono (cylinderField_support_subset L R)

theorem cylinderField_contDiff (L R:ℝ) (hL:0<L) (hR:0<R):
    ContDiff ℝ (⊤:ℕ∞) (cylinderField L R):=by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw:0<w.im
  · exact (cylinderTest_contDiff L R hL hR).contDiffAt.smul (waistField_contDiffAt w hw)
  · have hn:w∉tsupport (cylinderTest L R):=fun hm=>hw (cylinderTest_tsupport_positive L R hL hR hm)
    apply (contDiffAt_const : ContDiffAt ℝ (⊤:ℕ∞) (fun _ : ℂ=>(0:ℂ)) w).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with v hv
    simp only [cylinderField,hv,zero_smul,Pi.zero_apply]

theorem cylinderField_divergence (L R:ℝ) (hL:0<L) (hR:0<R) (w:ℂ) (hw:0<w.im):
    (fderiv ℝ (cylinderField L R) w 1).re+(fderiv ℝ (cylinderField L R) w Complex.I).im=
      cylinderTest L R w/w.im^2+fderiv ℝ (cylinderTest L R) w (waistField w):=
  weighted_waistField_divergence _ w ((cylinderTest_contDiff L R hL hR).differentiable (by simp) w) hw

/-- Exact pointwise waist cancellation, including all graph/cuff overlap. -/
theorem cylinderField_zero_on_waist (L R:ℝ) (w:ℂ) (hx:w.re=0):
    cylinderField L R w=0:=by
  simp only [cylinderField,waistField_zero_on_waist w hx,smul_zero]

/-- The ACTUAL compact field satisfies the approved GG theorem on any
Borel positive region whose genuine frontier is locally finite inside H.
No smooth face chart/corner or full real-axis finiteness is assumed. -/
theorem actual_cylinder_compact_GG (L R:ℝ) (hL:0<L) (hR:0<R)
    (E:Set ℂ) (hE:MeasurableSet E)
    (hfront:∀K:Set ℂ,IsCompact K→K⊆{w:ℂ|0<w.im}→
      (Measure.hausdorffMeasure 1:Measure ℂ) (frontier E∩K)≠⊤):
    IntegrableOn (fun w:ℂ=>(fderiv ℝ (cylinderField L R) w 1).re+
      (fderiv ℝ (cylinderField L R) w Complex.I).im) E ∧
    IntegrableOn (fun w:ℂ=>‖cylinderField L R w‖) (frontier E)
      (Measure.hausdorffMeasure 1:Measure ℂ) ∧
    |∫w in E,(fderiv ℝ (cylinderField L R) w 1).re+
      (fderiv ℝ (cylinderField L R) w Complex.I).im|≤
      ∫w in frontier E,‖cylinderField L R w‖ ∂(Measure.hausdorffMeasure 1:Measure ℂ):=by
  obtain ⟨U,hU,hcomp,hpos,huf,hKU⟩:=compact_positive_rectangle_buffer
    (cylinderTestCompact L R) (cylinderTestCompact_isCompact L R) (cylinderTestCompact_positive L R)
  apply compact_test_localized {w:ℂ|0<w.im} E U hE hU hcomp hpos hfront huf
    (cylinderField L R) ((cylinderField_contDiff L R hL hR).of_le (by simp))
    (cylinderField_hasCompactSupport L R hL hR)
  exact ((closure_mono (cylinderField_support_subset L R)).trans
    (cylinderTest_tsupport_compact L R hL hR)).trans hKU

end WP.V5.Stage1.CylinderCompact
