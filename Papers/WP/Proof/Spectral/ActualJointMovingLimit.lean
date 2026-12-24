import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingLocalizedProbability
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingEdgeTheorem
import Papers.WP.Proof.Spectral.Hecke.Group.OriginalFunnelIdentification
import Papers.WP.Proof.Spectral.FixedEnergy.RareDeficitTrace
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Whole
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional
import Papers.WP.Proof.Spectral.Hecke.Profile.HeckeScalarBasics
import Papers.WP.Proof.Spectral.Funnel.LongWaist
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalFamily

/-! The moving spectral edge, Hecke frontier, relative traces and disjoint funnels. -/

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

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External
open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.SharpCountMatching
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.HeckeScalarProof WP.V5.Critical.DisjointPants
open WP.Geometry.HyperbolicModel WP.V5.Spectral.FunnelModes
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped ENNReal UpperHalfPlane MatrixGroups _root_.Topology BigOperators

theorem joint_wp_moving_actual_localized_prefix_of_original_catalogue :
    ∀ (n : ℕ → ℕ)
    (_hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (_hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (j : ℕ) (ε : ℝ) (_hε : 0<ε),
    (∀ δ : ℝ, 0<δ → ∀ᶠ g in atTop, movingLocalizedAreaBound n g ≤ (g:ℝ)^δ) ∧
    Tendsto (fun g => (wpProbability (G₀) g (n g)).real {X |
      ¬OriginalMovingLocalizedPrefix (T:=(T₀)) (AC:=(AC₀)) (closed_source_graph_certificates W₀)
        g (n g) X j ε (movingLocalizedAreaBound n g)})
      atTop (𝓝 0) :=
  wp_moving_actual_localized_prefix_of_original_catalogue U₀ B₀ W₀ (markedBoundarySource J₀) T₀
    AC₀ K₀ R₀ μ₀ FunnelLongWaist.literalFunnelFamily (by unfold WP.Stable; omega)
      (closed_source_graph_certificates W₀) Y₀ X₀ Λ₀ normalizedHuangBump
        SchulzeExact.literalNormalSourceFamily
          NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
            WP.Topology.PlanarRegions.classics

end WP.V5.Stage1.LiteralCutTransplant

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External
open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.HeckeScalarProof WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.LocalizedLowerCount
open scoped UpperHalfPlane ENNReal NNReal _root_.Topology

theorem joint_wp_moving_spectral_edge_theorem16_1 :
    ∀ (n : ℕ → ℕ)
    (_hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (_hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop),
    let μ (g : ℕ) := wpProbability (G₀) g (n g)
    let Ξ (g : ℕ) := movingSourceDeficitPoint (closed_source_graph_certificates W₀) (Y₀) g (n g)
    LawConverges μ Ξ movingEdgePoissonLaw id ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun g => ∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
      (Ξ g X).toMeasure {x : EdgeDeficit | a≤x.val} ∂μ g)
      atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a)))) ∧
    (∀ (d : ℕ) (a : Fin d → ℝ), (∀ i, 0 < a i) →
      LawConverges μ (fun g X i => (Ξ g X).toMeasure {x : EdgeDeficit | a i≤x.val})
        movingEdgePoissonLaw
        (fun (ξ : PointMeasure EdgeDeficit) i => ξ.toMeasure {x : EdgeDeficit | a i≤x.val})) ∧
    LawConverges μ (fun g X => (1/4-sourceActualGap (W₀) (closed_source_graph_certificates W₀) g
      (n g) X)/(cuspScale g (n g))^2)
      (movingEdgeFrechetLaw : Measure ℝ) id ∧
    (∀ j : ℕ, Tendsto (fun g => (μ g).real {X | ¬MovingSimplePrefix j (Ξ g X)}) atTop (𝓝 0)) ∧
    (∀ j : ℕ, LawConverges μ
      (fun g X (i : Fin j) => movingOrderedDeficit (Ξ g X) i.val) movingArrivalPoissonLaw
      (fun ξ (i : Fin j) => edgeIntensityConstant / (orderedPoint ξ i.val).toReal)) ∧
    (∀ δ : ℝ, 0<δ → ∀ᶠ g in atTop, movingLocalizedAreaBound n g ≤ (g:ℝ)^δ) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      ∃ E : ∀ g, Set ((G₀).Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (E g)) ∧ Tendsto (fun g => μ g (E g)) atTop (𝓝 1) ∧
        ∀ g X, X ∈ E g →
          OriginalMovingLocalizedPrefix (T:=(T₀)) (AC:=(AC₀)) (closed_source_graph_certificates
            W₀) g (n g) X j ε (movingLocalizedAreaBound n g) :=
  wp_moving_spectral_edge_theorem16_1 U₀ B₀ W₀ (markedBoundarySource J₀) T₀ AC₀ K₀ R₀ μ₀
    FunnelLongWaist.literalFunnelFamily (by unfold WP.Stable; omega)
      (closed_source_graph_certificates W₀) Y₀ X₀ Λ₀ normalizedHuangBump
        SchulzeExact.literalNormalSourceFamily
          NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
            WP.Topology.PlanarRegions.classics

end WP.V5.Stage1.LiteralCutTransplant

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.BasedCarrier
open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification
open Axial.CyclicCoordinates ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.PantsGeneratingPair WP.V5.Stage1.PantsWaistAnchor WP.V5.Stage1.FermiCollar
open WP.V5.Spectral WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeCoreFrontierProof WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Spectral.HeckePoincareProof WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Spectral.FunnelModes
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

theorem joint_original_hecke_funnel_identification :
    ∀ (s : Waist),
    let Γ := actualFunnelGroup s
    let _ := (FunnelLongWaist.literalFunnelFamily).discrete s
    let _ := (FunnelLongWaist.literalFunnelFamily).free s
    let w := 2*Real.cosh (s.val/4)
    let Λ := sourceParabolicAtWaist s.val s.property
    let AB := parabolicA w*parabolicB w
    let x : Fin 1 → ℝ := fun _ => s.val
    let hx : ∀ i, 0 < x i := fun _ => s.property
    let _ := metricSpaceFromSpecification Λ
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift Λ
        (sourceCoherentLiftAtWaist s.val s.property))
    (twoParabolicGroup w).relIndex (heckeGroup w) = 2 ∧
      (∀ (a : twoParabolicGroup w) (m : ℕ), 0 < m → a^m=1 → a=1) ∧
      Nat.card (ParabolicCuspClass Γ) = 2 ∧
      Matrix.trace AB.val = 2-w^2 ∧
      translationLength AB = s.val ∧
      OrbitSurface.projection Γ '' axisSet (QuotientGroup.mk AB : PSL2) =
        frontier (imageDomain Γ (CoreCover.coreDomain Λ.val.group)) ∧
      (∃ (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|),
        ((γ : SL(2,ℝ)) = AB ∨ (γ : SL(2,ℝ)) = AB⁻¹) ∧ translationLength (γ : SL(2,ℝ)) = s.val ∧
        let Cell := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)
        InjOn (OrbitSurface.projection Γ) Cell ∧
        OrbitSurface.projection Γ '' Cell = (imageDomain Γ (CoreCover.coreDomain Λ.val.group))ᶜ) ∧
      (∀ X : (G₀).Moduli 0 3 (carrierBoundaryLengths 2 x),
        ∃ e : ((markedBoundaryFamily J₀).realize 0 2 1
          (show WP.Stable 0 3 from (by unfold WP.Stable; omega)) x hx X).model.surface.Point ≃ᵢ
            CorePoint Λ,
          MeasurePreserving e ((markedBoundaryFamily J₀).realize 0 2 1 (show WP.Stable 0 3 from
            (by unfold WP.Stable; omega)) x hx X).model.surface.area (coreArea Λ)) ∧
      surfaceCriticalExponent Λ = heckeExponent w ∧
      heckeDeficit w = 1/4 - actualFunnelEnergy (FunnelLongWaist.literalFunnelFamily) s :=
  original_hecke_funnel_identification J₀ (markedBoundaryFamily J₀) (markedBoundarySource
    J₀).native FunnelLongWaist.literalFunnelFamily (by unfold WP.Stable; omega)

end WP.V5.Spectral.HeckeIndexTwoProof

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.BasedCarrier
open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification
open Axial.CyclicCoordinates ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.PantsGeneratingPair WP.V5.Stage1.PantsWaistAnchor WP.V5.Stage1.FermiCollar
open WP.V5.Spectral WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeCoreFrontierProof WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Spectral.HeckePoincareProof WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Spectral.FunnelModes
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

theorem joint_original_AB_waist_is_full_frontier :
    ∀ (s : Waist),
    let Γ := actualFunnelGroup s
    let _ := (FunnelLongWaist.literalFunnelFamily).discrete s
    let _ := (FunnelLongWaist.literalFunnelFamily).free s
    let w := 2*Real.cosh (s.val/4)
    let Λ := sourceParabolicAtWaist s.val s.property
    let AB := parabolicA w*parabolicB w
    ∃ c : Classes.Primitive Γ, Classes.length Γ c = s.val ∧
      Classes.trace Γ c = OrbitSurface.projection Γ '' axisSet (QuotientGroup.mk AB : PSL2) ∧
      Classes.trace Γ c = frontier (imageDomain Γ (CoreCover.coreDomain Λ.val.group)) ∧
      ∃ (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|),
        ((γ : SL(2,ℝ)) = AB ∨ (γ : SL(2,ℝ)) = AB⁻¹) ∧ translationLength (γ : SL(2,ℝ)) = s.val ∧
        let Cell := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)
        InjOn (OrbitSurface.projection Γ) Cell ∧
        OrbitSurface.projection Γ '' Cell = (imageDomain Γ (CoreCover.coreDomain Λ.val.group))ᶜ :=
  original_AB_waist_is_full_frontier J₀ (markedBoundaryFamily J₀) (markedBoundarySource
    J₀).native FunnelLongWaist.literalFunnelFamily (by unfold WP.Stable; omega)

end WP.V5.Spectral.HeckeIndexTwoProof

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Spectral.HeckeProfileProof
open WP.V5.Spectral.NativeFullAssembly WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry
open WP.V5.Spectral.FunnelEnergyProof
open Set Filter MeasureTheory Real
open scoped _root_.Topology CompactlySupported ENNReal

theorem joint_actual_rare_fixed_physical_deficit_trace :
    ∀ (g n : ℕ → ℕ) (_hg : Tendsto g atTop atTop) (_hn : Tendsto n atTop atTop)
    (_hRare : Tendsto (fun i => (n i : ℝ) / sqrt (g i : ℝ)) atTop (𝓝 0))
    (φ : ℝ → ℝ) (hφ : Continuous φ) (δ : ℝ) (hδ : 0 < δ)
    (hzero : ∀ d : ℝ, 0 ≤ d → d < δ → φ d = 0),
    let f := fixedPhysicalDeficitTest φ hφ δ hδ hzero
    let μ := edgeIntensityConstant * ∫ y in Ici (0 : ℝ), φ (edgeProfile y)
    Tendsto (fun i => ((∫ X,actualPositiveEnergyTest (A := U₀) (W₀)
      (closed_source_graph_certificates W₀) (g i) (n i) X f
      ∂wpProbability (G₀) (g i) (n i)) - ((n i : ℝ) * (n i - 1 : ℝ) / g i) * μ) /
        ((n i : ℝ)^2 / g i)) atTop (𝓝 0) :=
  actual_rare_fixed_physical_deficit_trace G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) X₀ Λ₀
    (closed_source_graph_certificates W₀) SchulzeExact.literalNormalSourceFamily
      NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
        WP.Topology.PlanarRegions.classics normalizedHuangBump

end WP.V5.Stage1.FixedEnergy

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Spectral.HeckeProfileProof
open WP.V5.Spectral.NativeFullAssembly WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry
open WP.V5.Spectral.FunnelEnergyProof
open Set Filter MeasureTheory Real
open scoped _root_.Topology CompactlySupported ENNReal

theorem joint_actual_rare_deficit_relative_trace :
    ∀ (g n : ℕ → ℕ) (_hg : Tendsto g atTop atTop) (_hn : Tendsto n atTop atTop)
    (_hRare : Tendsto (fun i => (n i : ℝ) / sqrt (g i : ℝ)) atTop (𝓝 0))
    (f : C_c(ActualOperator.LowEnergy,ℝ)),
    let μ := edgeIntensityConstant * ∫ y in Ici (0 : ℝ), deficitProfileTest f y
    Tendsto (fun i => ((∫ X,actualPositiveEnergyTest (A := U₀) (W₀)
      (closed_source_graph_certificates W₀) (g i) (n i) X f
      ∂wpProbability (G₀) (g i) (n i)) - ((n i : ℝ) * (n i - 1 : ℝ) / g i) * μ) /
        ((n i : ℝ)^2 / g i)) atTop (𝓝 0) :=
  actual_rare_deficit_relative_trace G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) X₀ Λ₀
    (closed_source_graph_certificates W₀) SchulzeExact.literalNormalSourceFamily
      NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
        WP.Topology.PlanarRegions.classics normalizedHuangBump

end WP.V5.Stage1.FixedEnergy

namespace WP.V5.Stage1.AllPantsNeighborhood

open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open Set MeasureTheory Filter WP.RandomGeometry WP.Critical WP.External
open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PantsCluster
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.CutNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

theorem joint_all_original_pants_neighborhood_measurable_envelope :
    ∀ (d S radius:ℝ)(_hd:0<d)(_hdS:d<S)(_hRadius:0≤radius)(c:ℝ)(_hc:0<c),
    ∃C:ℝ,0<C ∧ ∀n:ℕ→ℕ,Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)→
      ∃E:(g:ℕ)→Set ((G₀).Moduli g (n g) (fun _=>0)),(∀ᶠg in atTop,
        MeasurableSet (E g) ∧ (wpProbability (G₀) g (n g)) (E g)≤ENNReal.ofReal
          (C*(g:ℝ)^(-1/2:ℝ)) ∧
        ∀X:(G₀).Moduli g (n g) (fun _=>0),X∉E g→
        ∃(k:ℕ)(κ:Fin k→(H₀).Primitive g (n g) X)(o:(T₀).Orbit g (n g) k)(hκ:(T₀).orbitMem o X κ)
          (leaf:Fin k→Fin ((T₀).cut o).components),
          Function.Injective κ ∧
          (∀γ:(H₀).Primitive g (n g) X,
            ((H₀).length γ∈Icc d S ∧ ∃U:Finset (Fin (n g)),(H₀).planarSide γ=some U ∧ U.card=2)↔
              ∃i,κ i=γ) ∧
          (∀i,PantsLeafData ((T₀).cut o) i (leaf i)) ∧
          (∀i,(H₀).length (κ i)∈Icc d S) ∧
          (∀i,((T₀).cut o).cuspSet {leaf i}=(H₀).planarLabels (κ i)) ∧
          (∀(Q:IntrinsicPiece ((A₀).model g (n g) X))
            (_QD:IntrinsicRegionData ((A₀).model g (n g) X) Q)
            (_QB:IntrinsicBoundaryData ((A₀).model g (n g) X) Q)
            (_hp:HasPantsTopology Q.model)
            (_hWin:∀j,Q.model.curves.length (Q.boundary.curve j)∈Icc d S),
            ∃i:Fin k,
              (∀j,Q.primitiveProjection (Q.boundary.curve j)=(A₀).primitiveEquiv g (n g) X (κ
                i)) ∧
              Nonempty (SameImageCompletionData Q (((K₀).cut o X κ hκ).piece (leaf i))) ∧
              Q.point '' intrinsicInterior Q.model=
                (((K₀).cut o X κ hκ).piece (leaf i)).point ''
                  intrinsicInterior (((K₀).cut o X κ hκ).piece (leaf i)).model ∧
              range Q.point=range (((K₀).cut o X κ hκ).piece (leaf i)).point) ∧
          ∀l:SL2Lift (sourceDeck ((A₀).model g (n g) X).surface),
          let B:=(A₀).model g (n g) X
          let hB:=(AC₀).complete_domain g (n g) X
          let _:=source_lift_discrete B.surface l
          let _:=source_lift_free B.surface l
          let F:=cutClasses B.surface hB B.curves l (physicalCut (A₀) X κ)
          (∃(z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F),
            ∀i,sourceImage B hB l F (z i)=(((K₀).cut o X κ hκ).piece (leaf i)).point ''
              intrinsicInterior (((K₀).cut o X κ hκ).piece (leaf i)).model) ∧
          ∀(z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F)
            (_hY:∀i,sourceImage B hB l F (z i)=(((K₀).cut o X κ hκ).piece (leaf i)).point ''
              intrinsicInterior (((K₀).cut o X κ hκ).piece (leaf i)).model),
            Function.Injective (jointNeighborhoodProjection l.group (fun _:Fin k=>F) z (fun
              _=>radius)) ∧
            (∀i,InjOn (ambientMap l.group F (z i)) (coreNeighborhood l.group F (z i) radius)) ∧
            Pairwise (fun i j=>Disjoint
              (ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) radius)
              (ambientMap l.group F (z j) '' coreNeighborhood l.group F (z j) radius))) ∧
        Tendsto (fun g=>(wpProbability (G₀) g (n g)) (E g)) atTop (𝓝 0) ∧
        Tendsto (fun g=>(wpProbability (G₀) g (n g)).real (E g)ᶜ) atTop (𝓝 1) :=
  all_original_pants_neighborhood_measurable_envelope A₀ T₀ AC₀ K₀ W₀ J₀ μ₀

end WP.V5.Stage1.AllPantsNeighborhood


namespace WP.V5.Spectral.HeckeProfileProof

open WP.V5.Task2.CriticalMoving Filter Set
open scoped _root_.Topology

theorem joint_hecke_endpoints_and_monotonicity :
    heckeExponent 2 = 1 ∧ StrictAntiOn heckeExponent (Ici 2) ∧
    Tendsto heckeExponent atTop (𝓝 (1 / 2)) ∧
    ContinuousOn heckeDeficit (Ici 2) ∧ StrictAntiOn heckeDeficit (Ici 2) ∧
    heckeDeficit 2 = 1/4 ∧ Tendsto heckeDeficit atTop (𝓝 0) :=
  ⟨hecke_exponent_estimates.1, hecke_exponent_estimates.2.1,
    hecke_exponent_estimates.2.2.2.2.1, heckeDeficit_continuousOn, heckeDeficit_strictAntiOn,
    heckeDeficit_at_two, heckeDeficit_tendsto_zero⟩

end WP.V5.Spectral.HeckeProfileProof
