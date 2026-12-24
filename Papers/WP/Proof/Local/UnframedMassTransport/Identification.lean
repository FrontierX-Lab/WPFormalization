import Papers.WP.Proof.Local.DoublyPointedSurface.BorelPresentation
import Papers.WP.Proof.Local.HyperbolicLawReconstruction.Annealed
import Papers.WP.Proof.Local.InvariantLaw.QuotientLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe v w
open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.UnframedMassTransport
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.DoubleSurface WP.V5.Local.Factorial WP.V5.MeasuredGeometry
open WP.V5.Local.SurfaceRooting
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

/-- Two actual limits of the SAME original WP ball law identify the original
unframed candidate; no inverse framed selector or law field is used. -/
theorem original_annealed_law_eq_unframed
    (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (lam : ℝ) (L : Measure (HyperbolicClass C)) (hL : AnnealedAt B C lam L)
    (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto g atTop atTop)
    (hd : Tendsto (fun k => cuspDensity (g k) (n k)) atTop (𝓝 lam))
    (η : Measure SurfaceGroup) (hη : IsProbabilityMeasure η)
    (hBall : ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
      (wpBallLaw B C (g k) (n k) (hs k) r)
      (η.map (fun Γ => quotientBall C Γ r))) atTop (𝓝 0)) :
    L=unframedQuotientLaw C η := by
  let _ : IsProbabilityMeasure L := hL.1
  let _ : IsProbabilityMeasure η := hη
  let _ : IsProbabilityMeasure (unframedQuotientLaw C η) := unframedQuotientLaw_isProbability C η
  apply HyperbolicLaw.finite_law_eq_of_integer_ball_laws C L (unframedQuotientLaw C η)
  intro N
  let _ : IsProbabilityMeasure (ballLaw C L (N : ℝ≥0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hyperbolicBall C N).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (ballLaw C (unframedQuotientLaw C η) (N : ℝ≥0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hyperbolicBall C N).aemeasurable).mpr inferInstance
  let _ (k : ℕ) : IsProbabilityMeasure (wpBallLaw B C (g k) (n k) (hs k) (N : ℝ≥0)) :=
    wpBallLaw_isProbability B C (g k) (n k) (hs k) N (hpos k)
  apply WindowProjective.event_tv_limit_unique
    (fun k => wpBallLaw B C (g k) (n k) (hs k) (N : ℝ≥0)) _ _
    (hL.2 g n hs hpos hg hd N)
  simpa only [InvariantLaw.unframedQuotientLaw_ballLaw] using hBall N

end WP.V5.Local.UnframedMassTransport
