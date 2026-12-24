import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalTwoCuspFiniteSpectrum
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPositiveCoreTopology
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMarkedPositiveWaistWall
import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.Actual

/-! Primitive counting measure on the actual bordered convex core of the two-parabolic model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Stage1.FunnelSmoothFamily
open WP.Geometry.HyperbolicModel ConvexDomain WP.Geometry.HyperbolicCusps
open WP.External.HyperbolicPacking

def originalCoreCountingMeasure {S : QuotientSurface.{0}} (A : PrimitiveGeometry.{0, 0} S) :
    Measure ℝ≥0 :=
  Measure.sum fun γ : A.Primitive => Measure.dirac (Real.toNNReal (A.length γ))

theorem original_core_measure_independent {S T : QuotientSurface.{0}} (h : S = T)
    (A : PrimitiveGeometry.{0, 0} S) (B : PrimitiveGeometry.{0, 0} T) :
    originalCoreCountingMeasure A = originalCoreCountingMeasure B := by
  subst T
  have hback (U V : PrimitiveGeometry.{0, 0} S) (c : U.Primitive) :
      U.classOf (V.representative (V.classOf (U.representative c))) = c :=
    ((U.class_eq_iff _ _).mpr ((V.class_eq_iff _ _).mp
      (V.class_representative (V.classOf (U.representative c))))).trans
        (U.class_representative c)
  let e : A.Primitive ≃ B.Primitive :=
    ⟨B.classOf ∘ A.representative, A.classOf ∘ B.representative, hback A B, hback B A⟩
  have he (c) : B.length (e c) = A.length c := B.period_class (A.representative c)
  rw [originalCoreCountingMeasure, originalCoreCountingMeasure, ← Measure.sum_comp_equiv e]
  simp only [comp_def, he]

def originalTwoCuspCore (s : Waist) : BorderedGeometry.{0, 0} :=
  let Λ := sourceParabolicAtWaist s.val s.property
  let : IsCancelSMul (Deck Λ) ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  CoreDoubleSeam.coreBorderedGeometry (Deck Λ) (literalWaistLift s)
    (sourceParabolicAtWaist_fg s.val s.property) (sourceParabolicAtWaist_noncyclic s.val s.property)

def originalTwoCuspMeasure (s : Waist) : Measure ℝ≥0 :=
  originalCoreCountingMeasure (originalTwoCuspCore s).curves

theorem original_two_cusp_core_identification (s : Waist) :
    (originalTwoCuspCore s).genus = 0 ∧ (originalTwoCuspCore s).cusps = 2 ∧
    (originalTwoCuspCore s).boundaries = 1 ∧
    originalTwoCuspMeasure s = originalPantsSpectrum ⟨s.val, s.property.le⟩ := by
  let Λ := sourceParabolicAtWaist s.val s.property
  let : IsCancelSMul (Deck Λ) ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let l := literalWaistLift s
  have ht := literal_positive_core_exact_topological_type s
  refine ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_⟩
  have hfg := sourceParabolicAtWaist_fg s.val s.property
  have hnc := sourceParabolicAtWaist_noncyclic s.val s.property
  exact original_core_measure_independent
    (CoreDoubleSeam.coreBorderedGeometry_surface (Deck Λ) l hfg hnc)
    (originalTwoCuspCore s).curves (CoreCatalogue.corePrimitiveGeometry (Deck Λ) l hfg hnc)

end WP.V5.Spectral.SchulzeExact
