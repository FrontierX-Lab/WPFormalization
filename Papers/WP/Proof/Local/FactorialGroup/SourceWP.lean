import Papers.WP.Proof.Local.FactorialGroup.GroupLimit
import Papers.WP.Proof.Local.AreaRootedBalls.SourceLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe v w
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.FactorialGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.WindowGroup WP.V5.Local.SurfaceRooting WP.V5.Local.Statements
open WP.V5.Local.Joint WP.V5.Local.AreaRootedBalls WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- The exact statistical handoff is now at the ORIGINAL positive-order
factorial measures. The uniform primitive cap, finite inversion, zero-radius
identity, full-window consistency and actual group construction are internal;
the actual asymptotic factorial estimates are still visible OWN inputs. -/
theorem source_wp_group_and_ball_limit_of_factorial_cauchy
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
      (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
        ((surfaceRootedWPLaw B (g k) (n k) (hs k)).map (fun Γ => actualFullWindow Γ N))
        (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) ∧
      ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
        (wpBallLaw B C (g k) (n k) (hs k) r)
        (η.map (fun Γ => quotientBall C Γ r))) atTop (𝓝 0) := by
  let ρ : ℕ → Measure SurfaceGroup := fun k => surfaceRootedWPLaw B (g k) (n k) (hs k)
  have hρ (k : ℕ) : IsProbabilityMeasure (ρ k) :=
    surfaceRootedWPLaw_isProbability B (g k) (n k) (hs k) (hpos k)
  obtain ⟨η,hη,hwindow,hball⟩ := factorial_cauchy_actual_group_and_ball_limit C ρ hρ hF
  refine ⟨η,hη,hwindow,fun r => ?_⟩
  simpa only [wpBallLaw_eq_rooted_surface_pushforward] using hball r
end WP.V5.Local.FactorialGroup
