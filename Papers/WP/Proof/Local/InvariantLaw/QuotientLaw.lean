import Papers.WP.Proof.Local.InvariantLaw.IRS
import Papers.WP.Proof.Local.FrameRight.Limit
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.Local.FullWindowProjective.BallComparison
import Papers.WP.Proof.Local.Targets.WPBallSampling

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe v w
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.InvariantLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.External WP.External.HyperbolicPacking

/-- The ball law of the SAME unframed complete quotient is the original
whole-metric/unnormalized-area actual group-ball pushforward. -/
theorem unframedQuotientLaw_ballLaw (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (r : ℝ≥0) :
    ballLaw C (unframedQuotientLaw C η) r=η.map (fun Γ => quotientBall C Γ r) := by
  rw [ballLaw,unframedQuotientLaw,
    Measure.map_map (measurable_hyperbolicBall C r) (measurable_hyperbolicQuotientClass C)]
  congr 1
  funext Γ
  exact QuotientClassBorel.measuredBall_quotientClass C Γ r

open WP.V5.Local.Factorial.TVProof
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- For the original area/frame-rooted WP source, the exact unframed ball law
contracts total variation at the original primitive window `4r+1`. -/
theorem wp_ball_tv_le_primitive_window_tv (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0)
    (η : Measure SurfaceGroup) [IsFiniteMeasure η] (r : ℝ≥0) :
    totalVariationDistance (wpBallLaw B C g n hs r)
      (ballLaw C (unframedQuotientLaw C η) r) ≤
    totalVariationDistance
      ((surfaceRootedWPLaw B g n hs).map (fun Γ => primitiveConfigurationExact Γ (4*(r : ℝ)+1)))
      (η.map (fun Γ => primitiveConfigurationExact Γ (4*(r : ℝ)+1))) := by
  let := surfaceRootedWPLaw_isProbability B g n hs hpos
  rw [wpBallLaw_eq_rooted_surface_pushforward, unframedQuotientLaw_ballLaw]
  exact WP.V5.Local.WindowProjective.ball_law_tv_le_primitive_window_tv C
    (surfaceRootedWPLaw B g n hs) η r

/-- Source-facing IRS and actual unframed ball-law endpoint. The remaining
statistical estimate is exactly the original positive factorial Cauchy input,
not an invariant-law or ball-law result field. -/
theorem source_wp_surfaceIRS_unframed_ball_limit_of_factorial_cauchy
    (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0)
    (hF : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j → ∀ ε : ℝ, 0<ε →
      ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l → totalVariationDistance
        (expectedFactorialMeasure ((surfaceRootedWPLaw B (g k) (n k) (hs k)).map
          (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)
        (expectedFactorialMeasure ((surfaceRootedWPLaw B (g l) (n l) (hs l)).map
          (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)<ε) :
    ∃ η : Measure SurfaceGroup, IsSurfaceIRS η ∧
      IsProbabilityMeasure (unframedQuotientLaw C η) ∧
      ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
        (wpBallLaw B C (g k) (n k) (hs k) r)
        (ballLaw C (unframedQuotientLaw C η) r)) atTop (𝓝 0) := by
  obtain ⟨η,hη,hi,hPrim,_,_⟩ :=
    FrameRight.source_wp_invariant_group_primitive_and_ball_limit_of_factorial_cauchy B C g n hs hpos hF
  let : IsProbabilityMeasure η := hη
  refine ⟨η,actual_surfaceIRS_of_reframe_invariant η hi,
    unframedQuotientLaw_isProbability C η,?_⟩
  intro r
  let : IsProbabilityMeasure (unframedQuotientLaw C η) := unframedQuotientLaw_isProbability C η
  let : IsFiniteMeasure (ballLaw C (unframedQuotientLaw C η) r) := by
    unfold ballLaw
    infer_instance
  let (k : ℕ) : IsProbabilityMeasure (wpBallLaw B C (g k) (n k) (hs k) r) :=
    wpBallLaw_isProbability B C (g k) (n k) (hs k) r (hpos k)
  exact squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
    (fun k => wp_ball_tv_le_primitive_window_tv B C (g k) (n k) (hs k) (hpos k) η r)
    (hPrim (4*(r : ℝ)+1))

end WP.V5.Local.InvariantLaw
