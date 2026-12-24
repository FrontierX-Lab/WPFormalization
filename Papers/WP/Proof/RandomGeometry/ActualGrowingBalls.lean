import Papers.WP.Proof.Spectral.ActualJointEnergyTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Canonical
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary
import Papers.WP.Proof.Probability.StandardWiener
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.BrownianPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualNativeLocalEndpoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualNativeUntrimmedGHLaw

/-! Total variation at growing radii and the untrimmed obstruction on the canonical spine. -/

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
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Stage1.NativeQuotient

open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane
open Set
open Filter
open MeasureTheory
open ProbabilityTheory
open Common
open VertexRoot
open RootPrefixGeometry
open PhysicalLabelCutoff
open WP.V5.Brownian.BC.Geometry
open FiniteMarkedBorel
open FiniteUniformRootMark
open FiniteWPAreaLaw
open InfiniteAreaClassLaw
open InfiniteGraftBorel
open QInfiniteRealization
open GraftRealizationProposal
open RootSourceAttachment
open WP.V5.MeasuredGeometry
open WP.V5.Local
open WP.V5.Local.Representation
open WP.V5.Local.Statements
open WP.V5.Local.AreaRootedClasses
open WP.V5.Local.Factorial
open WP.V5.Local.Factorial.TVProof
open WP.V5.Local.QuotientClassBorel
open WP.V5.Local.WindowProjective
open WP.Probability.SpineClassicalProposal
open WP.External
open WP.External.HyperbolicPacking
open WP.V5.Local.Joint
open WP.V5.Local.WPSource
open GromovHausdorff
open StarFactor
open WP.V5.MeasuredGeometry.CompactProper
open WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Joint
open WP.Probability.Wiener
open WP.V5.Brownian.BC.FiniteForestGeometry

set_option maxHeartbeats 3200000 in
-- Specialize the marked sphere dictionary and the canonical infinite decoration simultaneously.
/-- Growing smooth hyperbolic balls with the original ambient distances. -/
theorem joint_growing_smooth_balls :
    let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
    let S := canonicalSpineSource halfType
    let C := quotientClassicalGeometry
    let hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2) := fun _ => by unfold WP.Stable; omega
    ∃ K : ℝ, 0 < K ∧
        let V (k : ℕ) (r : ℝ≥0) := totalVariationDistance
          (wpSmoothBallLaw B₀ C (k+1) (hs k) r)
          ((supportedSeedLaw S).map (starSmoothBall C r R))
        (∀ (α : ℝ) (hα : 0 < α), α ≤ 1 →
          limsup (fun k : ℕ => V k
            ⟨α * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
              mul_nonneg hα.le (Real.sqrt_nonneg _)⟩) atTop ≤ K * twoThirds α) ∧
        (∀ r : ℕ → ℝ≥0,
          Tendsto (fun k : ℕ => (r k : ℝ) / Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop (𝓝 0) →
          Tendsto (fun k => V k (r k)) atTop (𝓝 0)) := by
  let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
  let S := canonicalSpineSource halfType
  let hs (k : ℕ) : WP.Stable 0 ((k+1)+2) := by unfold WP.Stable; omega
  obtain ⟨σ, _, K, hK, h⟩ :=
    actual_wp_qstar_smooth_ball_tv_at_original_radii (M := A₀) (hc := (AC₀).complete_domain)
  let ν := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure ν := inferInstance
  have hB : IsBrownianReal B ν := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath ν B hB σ
  refine ⟨K,hK,?_⟩
  exact h quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource R B₀ hs
    (fun k => (W₀).typeData 0 ((k+1)+2) (hs k))
    (fun k => actualFiniteWPDictionary ((W₀).typeData 0 ((k+1)+2) (hs k)))
    S (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath

set_option maxHeartbeats 3200000 in
-- Specialize the marked sphere dictionary and the canonical infinite decoration simultaneously.
/-- Growing measured metric balls with the original ambient distances. -/
theorem joint_growing_measured_balls :
    let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
    let S := canonicalSpineSource halfType
    let C := quotientClassicalGeometry
    let hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2) := fun _ => by unfold WP.Stable; omega
    ∃ K : ℝ, 0 < K ∧
        let V (k : ℕ) (r : ℝ≥0) := totalVariationDistance
          ((wpGHPLaw C B₀ 0 ((k+1)+2) (hs k)).map (fun x => measuredBall x r))
          ((infiniteClassLaw R S).map (fun x => measuredBall x r))
        (∀ (α : ℝ) (hα : 0 < α), α ≤ 1 →
          limsup (fun k : ℕ => V k
            ⟨α * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
              mul_nonneg hα.le (Real.sqrt_nonneg _)⟩) atTop ≤ K * twoThirds α) ∧
        (∀ r : ℕ → ℝ≥0,
          Tendsto (fun k : ℕ => (r k : ℝ) / Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop (𝓝 0) →
          Tendsto (fun k => V k (r k)) atTop (𝓝 0)) := by
  let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
  let S := canonicalSpineSource halfType
  let hs (k : ℕ) : WP.Stable 0 ((k+1)+2) := by unfold WP.Stable; omega
  obtain ⟨σ, _, K, hK, h⟩ :=
    actual_wp_qstar_ball_tv_at_original_radii (M := A₀) (hc := (AC₀).complete_domain)
  let ν := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure ν := inferInstance
  have hB : IsBrownianReal B ν := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath ν B hB σ
  refine ⟨K,hK,?_⟩
  exact h quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource R B₀ hs
    (fun k => (W₀).typeData 0 ((k+1)+2) (hs k))
    (fun k => actualFiniteWPDictionary ((W₀).typeData 0 ((k+1)+2) (hs k)))
    S (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath

/-- On the same native seed law the untrimmed unit balls escape every GH compact set. -/
theorem joint_untrimmed_escape :
    let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
    let S := canonicalSpineSource halfType
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      ∀ K : Set GHSpace, IsCompact K →
        Tendsto (fun n => (infiniteClassLaw R S).real
          (untrimmedRawGHObservation (L n) (hL n) ⁻¹' K)) atTop (𝓝 0) := by
  intro R S L hL hScale K hK
  exact actual_qstar_untrimmed_gh_compact_probability_zero quotientClassicalGeometry R S L hL
    hScale K hK

end WP.V5.Brownian.BC.WPQStarClassCoupling
