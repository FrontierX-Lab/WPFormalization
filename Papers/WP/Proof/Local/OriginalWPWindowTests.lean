import Papers.WP.Proof.Local.OriginalWPFamilyLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProjectedPlaneLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneFromOriginalCLG

/-! The local test-function and simultaneous ball estimates on the actual WP source. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGeometry InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteGraftBorel FiniteMarkedBorel FiniteUniformRootMark
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking
open WP.Probability.SpineClassicalProposal
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.Classical.ConditionalTransport WP.V5.Task2.CriticalMoving.Joint
open WP.Probability.Wiener WP.V5.Brownian.BC.OriginalSourceFCLT
open WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open FiniteForestGeometry WP.V5.Stage1.NativeQuotient
open WP.V5.Local.AreaRootedClasses WP.V5.Local.AreaRootedBalls
open WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.Representation WP.V5.Local.InvariantLaw WP.V5.Local.HyperbolicLaw
open Set Filter MeasureTheory ProbabilityTheory
open scoped _root_.Topology NNReal ENNReal unitInterval
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective
open WP.V5.MeasuredGeometry.CompactBallRestriction
open WP.V5.Local.DoubleSurface
attribute [local instance] WP.V5.Local.DoubleSurface.compactGHP_secondCountable_proved

universe u v w

private theorem projectedTests {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}
    (_ : SourceBundle M hc) :
    type_of% (@actual_projected_plane_window_tests_of_finite_law_and_tangent_coupling
      P G H M hc) :=
  @actual_projected_plane_window_tests_of_finite_law_and_tangent_coupling P G H M hc

set_option maxHeartbeats 1800000 in
-- Compare the measured class readouts on the original Brownian and WP carriers.
/-- The actual projected laws satisfy the full family of local test bounds. -/
theorem originalWPWindowTests (hMin : PublishedBrownianMinimumDistanceLaw)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLim : Tendsto L atTop atTop) :
    let A : SupportedRealizations := Classical.choice supportedRealizations_nonempty
    let S := canonicalSpineSource halfType
    let μP := originalCLGPlaneLaw actual_radialWiener_escapes
    ∃ (hLift : NativeSeedLiftExists A) (hProb : ∀ n, IsProbabilityMeasure
      (nativeScaledProjectedProperLawOfExistence A hLift S (L n)⁻¹
        (inv_pos.mpr (hL n)) ((vWP*(L n) ^ 4)⁻¹).toNNReal)),
    let law (n : ℕ) : ProbabilityMeasure ProperGHP :=
      ⟨nativeScaledProjectedProperLawOfExistence A hLift S (L n)⁻¹
        (inv_pos.mpr (hL n)) ((vWP*(L n) ^ 4)⁻¹).toNNReal,hProb n⟩
    let planeLaw : ProbabilityMeasure ProperGHP := μP.map
        (fun w => toProperGHP (labelledPlane w.val))
    ∃ K : ℝ, 0 < K ∧
      (∀ (R : ℝ≥0), 0 < R → ∀ (radii : ℕ → ℝ≥0), (∀ i, 0 < radii i) →
        (∀ i, radii i ≤ R) →
        let J (q : ProperGHP) (i : ℕ) := measuredBall q (radii i)
        Tendsto (fun n => (law n).map J) atTop (𝓝 (planeLaw.map J)) ∧
        ∃ (α : ℕ → ℝ≥0) (η : ℕ → ℝ), (∀ j, 0 < α j) ∧ StrictAnti α ∧
          Tendsto α atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
          ∀ (j : ℕ) (G : BoundedContinuousFunction (ℕ → CompactGHP) ℝ)
            (a b : ℝ), a ≤ b → (∀ q, a ≤ G q ∧ G q ≤ b) →
            Filter.limsup (fun n =>
              |(∫ q, G q ∂((law n).map J).toMeasure) -
                ∫ q, G q ∂(planeLaw.map J).toMeasure|) atTop ≤
              (b-a) * (K * twoThirds (2 * (α j : ℝ)) + η j)) ∧
      (∀ (R : ℝ≥0), 0 < R → ∀ (G : BoundedContinuousFunction ProperGHP ℝ),
        (let _ : MetricSpace ProperGHP := properClassMetric; LipschitzWith 1 G) →
        Filter.limsup (fun n =>
          |(∫ q, G q ∂(law n).toMeasure) - ∫ q, G q ∂planeLaw.toMeasure|) atTop ≤
          2 * Real.exp (-(R : ℝ))) ∧
      Tendsto law atTop (𝓝 planeLaw) := by
  intro A S μP
  obtain ⟨spineScale, _, hTests⟩ := projectedTests B₀
  let ν := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure ν := inferInstance
  have hB : IsBrownianReal B ν := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath ν B hB spineScale
  have hTangent := actual_CLG_canonical_intermediate_scale actual_radialWiener_escapes
    actual_native_clgLifetimeTripletDensity
  have hGeo := actual_unitSphere_root_geodesic_ae_of_CLG_source normalizedFiniteSnakeLaw μP
    hTangent
  have hMarks := original_empirical_reroot_of_finite_distance_matrices
    normalizedFiniteSnakeLaw.toMeasure originalNormalizedFiniteRerootMatrices
  exact hTests quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource A B₀
    wpShapeStable (fun k => (W₀).typeData 0 ((k+1)+2) (wpShapeStable k))
    originalWPDictionary S (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath L hL hLim normalizedFiniteSnakeLaw
    μP hGeo hMarks hTangent (originalWPFinitaryLimit hMin).1

end WP.V5.Brownian.BC.WPQStarClassCoupling
