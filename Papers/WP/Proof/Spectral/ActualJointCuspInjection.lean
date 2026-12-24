import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ObservationInjection
import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.CompactPhysicalObservedFamily
import Papers.WP.Proof.Spectral.Cusps.ActualSpectralSplit
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Localized cusp observations on the model and in the transplanted window. -/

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

open WP.V5.Spectral WP.V5.Task2.CriticalMoving.Wrappers
local notation "U₀" => markedBoundaryCarrier AC₀ J₀ μ₀
local notation "Y₀" => actual_joint_spectral_regularity
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "X₀" => actualJointSpectralGeometry
local notation "Λ₀" =>
  WP.V5.AmbientSpectral.AmbientSpectralRealization.toLegacy (A := U₀)
    actualJointSpectralRealization

namespace WP.V5.Stage1.ObservedFamily

open Set MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Local
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Task2.CriticalMoving.Next

theorem joint_source_compact_physical_observed_trials :
    ∀ (d S : ℝ) (_hd : 0<d) (ζ : ℝ) (_hζ : 0<ζ),
      ∃ T : ℝ, 0<T ∧ ∀ s : Waist, s.val ∈ Icc d S → ActualObservedTrial s ζ T :=
  source_compact_physical_observed_trials J₀ FunnelLongWaist.literalFunnelFamily
    (by unfold WP.Stable; omega)

end WP.V5.Stage1.ObservedFamily

namespace WP.V5.Stage1.IsometricTransplant

open Set Filter MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection WP.V5.Stage1.CriticalComplement
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.CutCuspBands WP.V5.Stage1.LocalTrialTransport
open WP.V5.Stage1.MovingObservation WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Stage1.ActualSourceNoncompact
open scoped UpperHalfPlane MatrixGroups _root_.Topology

theorem joint_actual_isometric_observation_and_residual_window {k n : ℕ}
    (G : SurfaceGroup) (C : LabelledCuspGeometry G n)
    [DiscreteTopology C.lift.group] [IsCancelSMul C.lift.group ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group)] :
    let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
    ∀ (t b ζ : ℝ) (_ht : t < 1/4) (_hb : 0 < b) (_hζ : 0 ≤ ζ)
    (β : Fin k → ℝ) (_hβ : ∀ i, β i ∈ Icc b (t-b))
    (Γ : Fin k → Subgroup SL(2,ℝ))
    [∀ i, DiscreteTopology (Γ i)] [∀ i, IsCancelSMul (Γ i) ℍ]
    (U : ∀ i, Set (ActualPDE.Surface (Γ i))) (V : Fin k → Set (ActualPDE.Surface C.lift.group))
    (_hU : ∀ i, IsOpen (U i)) (_hV : ∀ i, IsOpen (V i))
    (e : ∀ i, U i ≃ₜ V i)
    (_hMetric : ∀ i (y : V i), ∃ L : Set (V i), IsOpen L ∧ y ∈ L ∧
      Isometry (fun x : L => ((e i).symm x.val).val))
    (γ : ∀ i, Γ i) (hγ : ∀ i, γ i ∈ primitiveParabolics (Γ i))
    (P : Fin k → SL(2,ℝ))
    (hFrame : ∀ i, inFrame (P i) (γ i) = unipotent 1 ∨ inFrame (P i) (γ i) = -unipotent 1)
    (l L : Fin k → ℝ) (hl : ∀ i, 0 < l i) (hlL : ∀ i, l i < L i) (hL : ∀ i, L i < 1/4)
    (u v : ∀ i, ActualPDE.Surface (Γ i) → ℂ)
    (hu : ∀ i, ActualPDE.IsSmoothSquareIntegrable (Γ i) (u i))
    (hv : ∀ i, MemLp (v i) 2 (OrbitSurface.area (Γ i)))
    (_hc : ∀ i, HasCompactSupport (u i)) (_hs : ∀ i, tsupport (u i) ⊆ U i)
    (_hSourceGraph : ∀ i, ((hu i).2.toLp (u i), (hv i).toLp (v i)) ∈
      ActualOperator.closedDifferentialGraph (Γ i)),
    let A := fun i => actualCuspBand (Γ i) (γ i) (P i) 1 (hFrame i) (cuspCutHeight 1 (L i))
      (cuspCutHeight 1 (l i))
    let hA : ∀ i, MeasurableSet (A i) := fun i =>
      (isCompact_actualCuspBand (Γ i) (γ i) (P i) 1 (hFrame i) (by norm_num) _
        _).isClosed.measurableSet
    let hAfin : ∀ i, OrbitSurface.area (Γ i) (A i) ≠ ⊤ := fun i => by
      change ActualPDE.surfaceArea (Γ i) (A i) ≠ ⊤
      rw [actual_period_band_area (Γ i) (γ i) (hγ i) (P i) (hFrame i) (l i) (L i) (hl i) (hlL i)
        (hL i)]
      exact ENNReal.ofReal_ne_top
    (∀ i, A i ⊆ U i) →
    (∀ i, inner ℂ ((hu i).2.toLp (u i))
      (normalizedObservationL2 (Γ i) (A i) (hA i) (hAfin i)) = 1) →
    (∀ i, ‖(hv i).toLp (v i) - (β i:ℂ) • (hu i).2.toLp (u i)‖ ≤ ζ) →
    let Δ := C.lift.group
    let B := fun i => transportedSet (e i) (A i)
    let fRaw := fun i => transport (e i) (fun x : U i => u i x.val)
    (Pairwise fun i j => Disjoint (tsupport (fRaw i) ∪ B i) (tsupport (fRaw j) ∪ B j)) →
    ∃ (f : Fin k → (ActualOperator.laplacian Δ hG).domain)
      (hB : ∀ i, MeasurableSet (B i)) (hfinB : ∀ i, OrbitSurface.area Δ (B i) ≠ ⊤),
      let h := fun i => normalizedObservationL2 Δ (B i) (hB i) (hfinB i)
      (∀ i, ((f i : ActualPDE.L2Space Δ) : ActualPDE.Surface Δ → ℂ) =ᵐ[OrbitSurface.area Δ] fRaw
        i) ∧
      (∀ i, ‖ActualOperator.laplacian Δ hG (f i)-(β i:ℂ) • (f i:ActualPDE.L2Space Δ)‖ ≤ ζ) ∧
      (actualCuspObservation Δ h).comp (actualTrialMap Δ (fun i => (f i:ActualPDE.L2Space Δ))) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k)) ∧
      ‖actualCuspObservation Δ h‖ ≤ 1 ∧
      (∀ i, ‖actualClosedWindowProjection Δ hG t (f i)-(f i:ActualPDE.L2Space Δ)‖ ≤ ζ/b) ∧
      ‖(actualCuspObservation Δ h).comp ((actualClosedWindowProjection Δ hG t).comp
        (actualTrialMap Δ (fun i => (f i:ActualPDE.L2Space Δ)))) -
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖ ≤ Real.sqrt k*(ζ/b) ∧
      (Module.finrank ℂ (actualWindowSpace Δ hG t)=k → Real.sqrt k*(ζ/b)<1 →
        Function.Injective ((actualCuspObservation Δ h).comp (actualWindowSpace Δ hG
          t).subtypeL) ∧
        actualWindowSpace Δ hG t ≤ (Cusps.cuspidalSubspace C.atlas)ᗮ ∧
        (Cusps.cuspidalLowMeasure C.atlas hG).restrict {p | p.val ≤ t} = 0 ∧
        (Cusps.residualLowMeasure C.atlas hG).restrict {p | p.val ≤ t} =
          (ActualOperator.lowEnergyMeasure Δ hG).restrict {p | p.val ≤ t}) :=
  actual_isometric_observation_and_residual_window (k := k) G C
    (ActualOperator.closedDifferentialGraph_singleValued C.lift.group)
    (Cusps.actual_low_eigenspace_split C.atlas _)

end WP.V5.Stage1.IsometricTransplant
