import Papers.WP.Proof.Local.FrameRight.SourceWP
import Papers.WP.Proof.Local.WindowConjugation.Limit
import Papers.WP.Proof.Local.FactorialGroup.SourceWP
import Papers.WP.Proof.Local.PrimitiveRecovery.TV

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe v w
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.FrameRight
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.SurfaceRooting
open WP.V5.Local.Factorial WP.V5.Local.WindowGroup WP.V5.Local.Statements WP.V5.Local.AreaRootedBalls
open WP.V5.Local.Joint WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- Prelimit invariance is now internally proved, for the SAME original WP law. -/
theorem actual_wp_limit_conjugation_invariant
    (B : SourceBundle A hcomplete) (g n : ℕ → ℕ)
    (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0)
    (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (ht : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((surfaceRootedWPLaw B (g k) (n k) (hs k)).map (fun Γ => actualFullWindow Γ N))
      (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) (h : PSL2) :
    η.map (fun Γ => reframedSurface Γ h)=η := by
  let ρ : ℕ → Measure SurfaceGroup := fun k => surfaceRootedWPLaw B (g k) (n k) (hs k)
  let (k : ℕ) : IsProbabilityMeasure (ρ k) :=
    surfaceRootedWPLaw_isProbability B (g k) (n k) (hs k) (hpos k)
  exact WindowConjugation.conjugation_invariant_of_actual_window_tv_limits ρ η h
    (fun k => actual_surfaceRootedWPLaw_conjugation_invariant B (g k) (n k) (hs k) h) ht

/-- Actual conjugation-invariant limit group, its ORIGINAL primitive processes,
and SAME rooted measured-ball laws. Only the genuine original positive-order
factorial Cauchy estimates remain statistical premises. -/
theorem source_wp_invariant_group_primitive_and_ball_limit_of_factorial_cauchy
    (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0)
    (hF : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j → ∀ ε : ℝ, 0<ε →
      ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l → totalVariationDistance
        (expectedFactorialMeasure ((surfaceRootedWPLaw B (g k) (n k) (hs k)).map
          (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)
        (expectedFactorialMeasure ((surfaceRootedWPLaw B (g l) (n l) (hs l)).map
          (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)<ε) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧
      (∀ h : PSL2, η.map (fun Γ => reframedSurface Γ h)=η) ∧
      (∀ R : ℝ, Tendsto (fun k => totalVariationDistance
        ((surfaceRootedWPLaw B (g k) (n k) (hs k)).map (fun Γ => primitiveConfigurationExact Γ R))
        (η.map (fun Γ => primitiveConfigurationExact Γ R))) atTop (𝓝 0)) ∧
      (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
        ((surfaceRootedWPLaw B (g k) (n k) (hs k)).map (fun Γ => actualFullWindow Γ N))
        (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) ∧
      ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
        (wpBallLaw B C (g k) (n k) (hs k) r)
        (η.map (fun Γ => quotientBall C Γ r))) atTop (𝓝 0) := by
  obtain ⟨η,hη,hfull,hball⟩ :=
    FactorialGroup.source_wp_group_and_ball_limit_of_factorial_cauchy B C g n hs hpos hF
  let : IsProbabilityMeasure η := hη
  let ρ : ℕ → Measure SurfaceGroup := fun k => surfaceRootedWPLaw B (g k) (n k) (hs k)
  let (k : ℕ) : IsProbabilityMeasure (ρ k) :=
    surfaceRootedWPLaw_isProbability B (g k) (n k) (hs k) (hpos k)
  exact ⟨η,hη,actual_wp_limit_conjugation_invariant B g n hs hpos η hfull,
    PrimitiveRecovery.actual_primitive_windows_tv_converge ρ η hfull,hfull,hball⟩

end WP.V5.Local.FrameRight
