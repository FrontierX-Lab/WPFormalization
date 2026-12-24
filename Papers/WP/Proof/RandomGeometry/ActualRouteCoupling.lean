import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.Coupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Canonical
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCGeometrySource
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Probability.StandardWiener
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.BrownianPath

/-! Physical separation and actual smooth ball coupling at the decoration route length. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.SmoothNativeBalls

open MeasureTheory ProbabilityTheory Set Filter
open scoped _root_.Topology NNReal ENNReal UpperHalfPlane MatrixGroups
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry GrowingPrefixTV
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint SelectedChildTipExtension
open ResidualChildPrefixKernel WholePrefixCoupling RawRootDecorationTV PhysicalLabelCutoff
open GraftRealizationProposal GraftQuotientBallTransfer PhysicalOpenMargin CoherentRootRealization
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Brownian.BC.FiniteForestGeometry WP.V5.Stage1.NativeQuotient WP.Probability.Wiener

/-- Use the actual finite realization and canonical infinite spine. The same
coupling controls the selected route, the failure probability and the
smooth ball metric with its restricted measure. -/
theorem joint_route_length_coupling :
    let S := canonicalSpineSource halfType
    let C := quotientClassicalGeometry
    let F := actualClassicalFiniteGeometrySource
    ∃ K : ℝ, 0 < K ∧
      ∀ (α : ℝ) (hα : 0<α),α≤1 → ∃ Q : ℕ → Measure CodeJoined,
        (∀ k,IsProbabilityMeasure (Q k) ∧
          (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
          (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
          (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
          (∀ᵐ p ∂Q k,FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
          (∀ᵐ p ∂Q k,unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth (twoThirds α) (k+2)))≤
            completeEventTV k+residualPrefixError (floorSqrtDepth (twoThirds α)) (k+2) ∧
          (∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2) ∧
          (∀ᵐ p ∂Q k,SampleBallComparison (k+2) (floorSqrtDepth (twoThirds α) (k+2)) p)) ∧
        limsup (fun k : ℕ =>
          (Q k).real (couplingFailureAtRouteLength (twoThirds α) α (k+2))) atTop≤
          K*twoThirds α ∧
        ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉couplingFailureAtRouteLength (twoThirds α) α (k+2) →
          SmoothPhysicalSuccess C F ⟨α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
            mul_nonneg hα.le (Real.sqrt_nonneg _)⟩ p := by
  intro S C F
  obtain ⟨σ, _, K, hK, h⟩ :=
    actual_alpha_two_thirds_smooth_physical_couplings_at_route_length
  refine ⟨K, hK, ?_⟩
  intro α hα hα1
  obtain ⟨Q, hQ, hlim⟩ := h C F S α hα hα1
  refine ⟨Q, hQ, ?_⟩
  let ν := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure ν := inferInstance
  have hB : IsBrownianReal B ν := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath ν B hB σ
  exact hlim (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath

end WP.V5.Brownian.BC.SmoothNativeBalls
