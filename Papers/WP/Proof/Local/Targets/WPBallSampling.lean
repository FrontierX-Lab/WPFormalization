import Papers.WP.Proof.Local.Targets.WPBallDefinitions
import Papers.WP.Proof.Local.AreaRootedBalls.SourceLaw

/-! Exact sampling on the original source: first G.wpProbability, then the
same surface's physical area root, then its restricted ambient measured ball.
No random ball observable or replacement probability source is a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open scoped UpperHalfPlane MatrixGroups NNReal
open Set MeasureTheory Topology
namespace WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.External
open WP.External.HyperbolicPacking WP.V5.MeasuredGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- The point p is the original ambient source point. The isometry is fixed
by the same universal covering projection, never selected as an observable. -/
theorem measurable_sourcePointBall (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (r : ℝ≥0) :
    Measurable (sourcePointBall B C g n hs X r) := by
  have hOld : BorelSpace (OrbitSurface (B.group g n hs X)) := inferInstance
  have hm : Measurable (B.pointIsometry g n hs X) := by
    let := metricSpaceFromSpecification (B.group g n hs X) (C.geometry _)
    let : TopologicalSpace (OrbitSurface (B.group g n hs X)) :=
      (metricSpaceFromSpecification (B.group g n hs X) (C.geometry _)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let : BorelSpace (OrbitSurface (B.group g n hs X)) := by
      change @BorelSpace _
        (metricSpaceFromSpecification (B.group g n hs X) (C.geometry _)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      rw [quotient_native_topology]
      exact hOld
    exact (B.pointIsometry g n hs X).continuous.measurable
  exact (WP.V5.Local.AreaRootedBalls.measurable_quotientBallAt_proved C (B.group g n hs X) r).comp hm

theorem measurable_sourceBallLaw (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => sourceBallLaw B C g n hs X r) := by
  exact WP.V5.Local.AreaRootedBalls.measurable_sourceBallLaw_proved B C g n hs r

theorem sourceBallLaw_isProbability (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (r : ℝ≥0) :
    IsProbabilityMeasure (sourceBallLaw B C g n hs X r) := by
  have ha : (A.model g n X).surface.area univ ≠ 0 := by
    rw [← B.area_eq_source g n hs X]
    exact (B.cofinite g n hs X).1
  have hsprob : IsProbabilityMeasure (B.sourceAreaRootLaw g n X) := by
    constructor
    change ((A.model g n X).surface.area univ)⁻¹ * (A.model g n X).surface.area univ = 1
    exact ENNReal.inv_mul_cancel ha (A.model g n X).surface.finite_area
  constructor
  rw [sourceBallLaw, Measure.map_apply (measurable_sourcePointBall B C g n hs X r)
    MeasurableSet.univ, Set.preimage_univ, hsprob.measure_univ]

theorem wpBallLaw_isProbability (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    IsProbabilityMeasure (wpBallLaw B C g n hs r) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  constructor
  rw [wpBallLaw, Measure.bind_apply MeasurableSet.univ
    (measurable_sourceBallLaw B C g n hs r).aemeasurable]
  have hm : ∀ X : G.Moduli g n (fun _ => 0), sourceBallLaw B C g n hs X r univ = 1 := by
    intro X
    exact (sourceBallLaw_isProbability B C g n hs X r).measure_univ
  simp only [hm, lintegral_const, measure_univ, mul_one]

/- The literal physical spatial average in (20.2), with the source area
measure and A=2π(2g−2+n) supplied by B.actualArea. -/
end WP.V5.Local.Statements
