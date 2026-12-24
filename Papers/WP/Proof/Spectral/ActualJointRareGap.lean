import Papers.WP.Proof.Spectral.FixedEnergy.RareGapCollisionProbability
import Papers.WP.Proof.Spectral.FixedEnergy.RarePantsMoments
import Papers.WP.Proof.External.BorderedGeodesicClassics
import Papers.WP.Proof.Spectral.Funnel.LongWaist
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalFamily
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional

/-! The rare-gap law and the first and second pants count estimates. -/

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

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CoreSL WP.V5.Local.BorderedWP WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PantsEnergy
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeTailMomentProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Critical.DisjointPants
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory Filter Real Asymptotics
open scoped UpperHalfPlane ENNReal _root_.Topology

theorem joint_wp_actual_rare_gap_from_original_source :
    ∀ (n : ℕ → ℕ) (_hn : Tendsto n atTop atTop)
    (_hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (_htq : t < 1/4),
    let μ g := wpProbability (G₀) g (n g)
    let Y g (X : (G₀).Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap (W₀)
      (closed_source_graph_certificates W₀) g (n g) X
    let N g := sourcePositiveCountNat (W₀) (closed_source_graph_certificates W₀) (Y₀) g (n g)
      (1/4-t) (sub_lt_self _ ht)
    let s g := (n g:ℝ)^2/g
    Tendsto (fun g => (∫ X,(N g X:ℝ) ∂μ g)/(s g)) atTop (𝓝
      (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X}/(s g)) atTop (𝓝
      (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X ∧ N g X=1}/(μ g).real {X | t ≤ Y g X}) atTop (𝓝
      1) :=
  fun n hn hRare =>
    wp_actual_rare_gap_from_original_source U₀ B₀ W₀ (markedBoundarySource J₀) T₀ AC₀ K₀ μ₀
      (closed_source_graph_certificates W₀) Y₀ X₀ Λ₀ FunnelLongWaist.literalFunnelFamily
        (by unfold WP.Stable; omega) SchulzeExact.literalNormalSourceFamily
          NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
            WP.Topology.PlanarRegions.classics normalizedHuangBump n hn hRare
              WP.Geometry.Classical.bordered_geodesic_classics

end WP.V5.Stage1.FixedEnergy

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof
open WP.V5.Stage1.PantsEnergy WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Critical.DisjointPants WP.V5.Local
open Set MeasureTheory Filter Real
open scoped _root_.Topology ENNReal

theorem joint_actual_rare_pants_expected_count :
    ∀ (n : ℕ → ℕ) (_hn : Tendsto n atTop atTop)
    (_hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (_ht : 0 < t) (_htq : t < 1/4),
    (∀ᶠ g in atTop, Integrable (fun X : (G₀).Moduli g (n g) (fun _=>0) =>
      (pantsEnergyCount (H₀) X (1/4-t):ℝ)) (wpProbability (G₀) g (n g))) ∧
    Tendsto (fun g => (∫ X : (G₀).Moduli g (n g) (fun _=>0), (pantsEnergyCount (H₀) X (1/4-t):ℝ)
      ∂wpProbability (G₀) g (n g))/((n g:ℝ)^2/g)) atTop (𝓝
        (edgeIntensityConstant*edgeProfileTailLength t)) :=
  actual_rare_pants_expected_count T₀ μ₀ FunnelLongWaist.literalFunnelFamily

end WP.V5.Stage1.FixedEnergy

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof
open WP.V5.Stage1.PantsEnergy WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Critical.DisjointPants WP.V5.Local
open Set MeasureTheory Filter Real
open scoped _root_.Topology ENNReal

theorem joint_actual_rare_disjoint_pants_pair_bound :
    ∀ (n : ℕ → ℕ) (_hn : Tendsto n atTop atTop)
    (_hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (_ht : 0 < t) (_htq : t < 1/4),
    let L := edgeWaistCutoff t 1
    let N g (X : (G₀).Moduli g (n g) (fun _=>0)) := windowCount (T₀) X L (fun _ : Fin 2 => Icc 0
      L)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      Integrable (fun X => (N g X:ℝ)) (wpProbability (G₀) g (n g)) ∧
      (∫ X, (N g X:ℝ) ∂wpProbability (G₀) g (n g)) ≤ C*((n g:ℝ)^2/g)^2 :=
  actual_rare_disjoint_pants_pair_bound T₀ μ₀

end WP.V5.Stage1.FixedEnergy
