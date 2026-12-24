import Papers.WP.Proof.Geometry.ActualPositiveBuffer.Localization
import Papers.WP.Proof.Geometry.ActualPositiveBuffer.Rectangle
import Papers.WP.Proof.Geometry.ActualCompactCalibration.CuspCutoff

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Stage1.PositiveBuffer
open WP.V5.Stage1.CompactCalibration

theorem strict_mem_interior_closedRectangle (a b c d : ℝ) (z : ℂ)
    (hz : z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d) :
    z ∈ interior (closedRectangle a b c d) := by
  let O : Set ℂ := {w | w.re ∈ Ioo a b ∧ w.im ∈ Ioo c d}
  have hO : IsOpen O :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have hs : O ⊆ closedRectangle a b c d := by
    intro w hw
    exact (closedRectangle_mem a b c d w).mpr
      ⟨⟨hw.1.1.le,hw.1.2.le⟩,⟨hw.2.1.le,hw.2.2.le⟩⟩
  exact interior_maximal hs hO hz

/-- A literal positive-height buffer with strict margins around the SAME
previously constructed compact cusp cutoff. -/
def cuspBuffer (R M : ℝ) : Set ℂ :=
  interior (closedRectangle (-(2*M+1)) (2*M+1)
    (Real.exp (-2*R)/2) (Real.exp (2*R)+1))

theorem cuspCutoff_tsupport_in_buffer (R M : ℝ) (hR : 0 < R) (hM : 0 < M) :
    tsupport (cuspCutoff R M) ⊆ cuspBuffer R M := by
  let K : Set ℂ := closedRectangle (-2*M) (2*M) (Real.exp (-2*R)) (Real.exp (2*R))
  have hs : Function.support (cuspCutoff R M) ⊆ K := by
    intro z hz
    rcases cuspCutoff_support_bounds R M hR hM hz with ⟨_,hx,hl,hu⟩
    apply (closedRectangle_mem _ _ _ _ _).mpr
    exact ⟨⟨by linarith [(abs_le.mp hx).1],(abs_le.mp hx).2⟩,hl,hu⟩
  have ht : tsupport (cuspCutoff R M) ⊆ K :=
    closure_minimal hs (closedRectangle_compact _ _ _ _).isClosed
  intro z hz
  rcases (closedRectangle_mem _ _ _ _ z).mp (ht hz) with ⟨hx,hy⟩
  apply strict_mem_interior_closedRectangle
  refine ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨?_,by linarith [hy.2]⟩⟩
  have hp := Real.exp_pos (-2*R)
  linarith [hy.1]

theorem cuspBuffer_geometry (R M : ℝ) (hR : 0 < R) (hM : 0 < M) :
    IsOpen (cuspBuffer R M) ∧ IsCompact (closure (cuspBuffer R M)) ∧
      closure (cuspBuffer R M) ⊆ {z : ℂ | 0 < z.im} ∧
      (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier (cuspBuffer R M)) ≠ ⊤ := by
  let K : Set ℂ := closedRectangle (-(2*M+1)) (2*M+1)
    (Real.exp (-2*R)/2) (Real.exp (2*R)+1)
  have hk : IsCompact K := closedRectangle_compact _ _ _ _
  have hsub : closure (interior K) ⊆ K := closure_minimal interior_subset hk.isClosed
  refine ⟨isOpen_interior, hk.of_isClosed_subset isClosed_closure hsub, ?_, ?_⟩
  · intro z hz
    have hy := ((closedRectangle_mem _ _ _ _ z).mp (hsub hz)).2.1
    have hp : 0 < Real.exp (-2*R)/2 := by positivity
    exact hp.trans_le hy
  · have hlo : Real.exp (-2*R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hup : 1 ≤ Real.exp (2*R) := Real.one_le_exp_iff.mpr (by linarith)
    have hf := closedRectangle_frontier_hausdorff_one_finite
      (-(2*M+1)) (2*M+1) (Real.exp (-2*R)/2) (Real.exp (2*R)+1)
      (by linarith) (by linarith)
    exact ne_top_of_le_ne_top hf (measure_mono frontier_interior_subset)

/-- The same actual compact cusp test needs local frontier length only on
compact subsets of H. No false global hypothesis across the real axis is added. -/
theorem actual_cusp_compact_calibration_local
    (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 0 < z.im} →
      (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier E ∩ K) ≠ ⊤)
    (R M : ℝ) (hR : 0 < R) (hM : 0 < M) :
    IntegrableOn (fun z : ℂ => cuspCutoff R M z / z.im^2 -
      fderiv ℝ (cuspCutoff R M) z Complex.I / z.im) E ∧
      IntegrableOn (fun z : ℂ => |cuspCutoff R M z| / |z.im|) (frontier E)
        (Measure.hausdorffMeasure 1 : Measure ℂ) ∧
      |∫ z in E, cuspCutoff R M z / z.im^2 -
        fderiv ℝ (cuspCutoff R M) z Complex.I / z.im| ≤
        ∫ z in frontier E, |cuspCutoff R M z| / |z.im|
          ∂(Measure.hausdorffMeasure 1 : Measure ℂ) := by
  obtain ⟨hU,hcomp,hpos,hbuf⟩ := cuspBuffer_geometry R M hR hM
  have hc : ContDiff ℝ 1 (cuspCutoff R M) :=
    (cuspCutoff_contDiff R M hR hM).of_le (by simp)
  have hspos := cuspCutoff_tsupport_positive R M hR hM
  have hsf : tsupport (planeTestField (cuspCutoff R M)) ⊆ cuspBuffer R M :=
    (closure_mono (planeTestField_support_subset (cuspCutoff R M))).trans
      (cuspCutoff_tsupport_in_buffer R M hR hM)
  have h := compact_test_localized {z : ℂ | 0 < z.im} E (cuspBuffer R M) hE hU hcomp hpos hfront hbuf
    (planeTestField (cuspCutoff R M)) (planeTestField_contDiff hc hspos)
    (planeTestField_hasCompactSupport (cuspCutoff_hasCompactSupport R M hR hM)) hsf
  simpa only [planeTestField_divergence hc hspos, planeTestField_norm] using h

end WP.V5.Stage1.PositiveBuffer
