import Papers.WP.Proof.Local.FiniteDensityLaw.WindowReference
import Papers.WP.Proof.Local.FrameRight.Limit
import Papers.WP.Proof.Local.InvariantLaw.Unique

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.SurfaceRooting WP.V5.Local.PrimitiveRecovery WP.V5.Local.SpatialInversion
open WP.V5.Local.Statements WP.V5.Local.AreaRootedBalls WP.V5.Local.WindowGroup
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The actual uniform original mean gives the genuine factorial TV Cauchy estimate.
The reference is a scalar test functional, not an assumed law or limit estimate. -/
theorem actual_factorial_cauchy_of_reference
    (SB : SourceBundle A hc) (gs ns : ℕ→ℕ) (hs : ∀k,WP.Stable (gs k) (ns k))
    (hpos : ∀k,G.wpMeasure (gs k) (ns k) (fun _=>0) univ≠0)
    (L : (N j : ℕ)→(WindowTuple (N:ℝ) j→ℝ)→ℝ)
    (hL : ∀N : ℕ,0<N→∀j : ℕ,1≤j→∀eps : ℝ,0<eps→∃K : ℕ,∀k : ℕ,K≤k→
      ∀f : WindowTuple (N:ℝ) j→ℝ,Measurable f→(∀a,‖f a‖≤1)→
      |(∫a,extendWindowTest f a ∂expectedFactorialMeasure
        ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
          (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)-L N j f|<eps) :
    ∀N : ℕ,0<N→∀j : ℕ,1≤j→∀eps : ℝ,0<eps→∃K : ℕ,
      ∀k l : ℕ,K≤k→K≤l→totalVariationDistance
        (expectedFactorialMeasure ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
          (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)
        (expectedFactorialMeasure ((surfaceRootedWPLaw SB (gs l) (ns l) (hs l)).map
          (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)<eps := by
  intro N hN j hj
  exact uniform_window_reference_implies_actual_factorial_tv_cauchy
    (fun k=>surfaceRootedWPLaw SB (gs k) (ns k) (hs k))
    (fun k=>surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hs k) (hpos k))
    (N:ℝ) j (L N j) (hL N hN j hj)

/-- Actual finite positive-density source sequence: no statistical Cauchy premise
remains. Primitive processes, full displacement windows and unnormalized measured
balls are all pushforwards of the SAME constructed probability on real groups. -/
theorem actual_finite_density_group_limit (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (gs ns : ℕ→ℕ) (hs : ∀k,WP.Stable (gs k) (ns k))
    (hpos : ∀k,G.wpMeasure (gs k) (ns k) (fun _=>0) univ≠0)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun k=>(ns k:ℝ)/(gs k:ℝ)) atTop (𝓝 lam))
    (C : QuotientClassicalGeometry) :
    ∃eta : Measure SurfaceGroup,IsProbabilityMeasure eta ∧
      (∀q : PSL2,eta.map (fun Gamma=>reframedSurface Gamma q)=eta) ∧
      (∀R : ℝ,Tendsto (fun k=>totalVariationDistance
        ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
          (fun Gamma=>primitiveConfigurationExact Gamma R))
        (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R))) atTop (𝓝 0)) ∧
      (∀N : ℕ,Tendsto (fun k=>totalVariationDistance
        ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
          (fun Gamma=>actualFullWindow Gamma N))
        (eta.map (fun Gamma=>actualFullWindow Gamma N))) atTop (𝓝 0)) ∧
      ∀r : ℝ≥0,Tendsto (fun k=>totalVariationDistance
        (wpBallLaw SB C (gs k) (ns k) (hs k) r)
        (eta.map (fun Gamma=>quotientBall C Gamma r))) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩:=exists_common_actual_window_reference SB W0 S lam hlam
  exact FrameRight.source_wp_invariant_group_primitive_and_ball_limit_of_factorial_cauchy
    SB C gs ns hs hpos (actual_factorial_cauchy_of_reference SB gs ns hs hpos L
      (hL T MI gs ns hs hg hd))

end WP.V5.Local.FiniteDensityLaw
