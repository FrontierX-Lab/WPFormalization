import Papers.WP.Proof.Critical.OriginalIntersections.Expectation
import Papers.WP.Proof.Critical.JointPoissonLimit
import Papers.WP.Proof.Probability.TwoColorRestrictionIndependence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.OriginalIntersections
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortBorderedLoopGeometry
open WP.External.ShortBorderedPeripheralGeometry WP.Critical MeasureTheory Filter
open scoped ENNReal _root_.Topology
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

include A AC Cuts

/-- Original intersecting-tuple expectation tends to zero, retaining the
same critical regime and the explicit ordinary geometry proposal. -/
theorem intersections_tendsto_zero
    (BG : ∀(B : BorderedGeometry.{u,w})(R : BoundaryRealization B),
      (intrinsicInterior B).Nonempty→PrimitiveBoundaryClassics B R ∧
        Nonempty (BorderedLoopStraighteningClassics B R) ∧ Nonempty (BorderedPeripheralClassics B R))
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (L : ℝ) (hL : 0≤L)
    (c : ℝ) (hc : 0<c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    Tendsto (fun g=>∫⁻X,allShortIntersectingSimpleTupleCount T X r L
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hb⟩:=half_power_expectation A T AC Cuts BG MI r L hL c hc
  have hz : Tendsto (fun g : ℕ=>ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul critical_half_power_tendsto_zero)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall (fun _=>bot_le)) (hb n hn)

/-- Full original two-spectrum PPP conclusion, still CONDITIONAL on the
unapproved ordinary geometry target. No extra statistical premise is used.
This does not replace or strengthen the old public theorem header. -/
theorem critical_skeleton_of_bordered_geometry
    (BG : ∀(B : BorderedGeometry.{u,w})(R : BoundaryRealization B),
      (intrinsicInterior B).Nonempty→PrimitiveBoundaryClassics B R ∧
        Nonempty (BorderedLoopStraighteningClassics B R) ∧ Nonempty (BorderedPeripheralClassics B R))
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0<c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    CriticalJointPoissonLimit T n c := by
  apply critical_jointPoissonLimit_of_short_intersections T MI RG
    WP.Probability.twoColorPoissonRestrictionIndependence n c hc hn
  intro r _hr L hL
  exact intersections_tendsto_zero A T AC Cuts BG MI r L hL c hc n hn

end WP.V5.Stage1.OriginalIntersections
