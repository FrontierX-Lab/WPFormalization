import Papers.WP.Proof.Spectral.Funnel.CoreArea.NativePantsArea
import Papers.WP.Proof.Spectral.Funnel.NativeActualCore.NativeTwoCuspActualCore
import Papers.WP.Proof.Spectral.Funnel.NativeCorePI1.LiftCoreTopology
import Papers.WP.Proof.Spectral.Funnel.Energy.LiteralWaistLift

/-! The exact2pi area is transported through the SAME native/full-core
measure identity and actual SL/PSL quotient map. Numerical native type alone
is never used to assign area to the literal funnel. -/
noncomputable section
set_option autoImplicit false
universe u v w
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.FunnelCoreAreaProof
open Set MeasureTheory WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Spectral.QuotientConjugacyProof WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel.ConvexDomain

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

lemma coreArea_univ_eq (Gamma : SurfaceGroup) :
    coreArea Gamma univ=convexCoreArea Gamma := by
  have h := congrArg (fun mu : Measure (OrbitSurface Gamma)=>mu univ)
    (coreArea_map Gamma (measurableSet_convexCoreRegion Gamma))
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ] at h
  exact h

theorem actual_funnel_coreArea (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    convexCoreArea (sourceParabolicAtWaist (x 0) (hx 0))=ENNReal.ofReal (2*Real.pi) := by
  obtain ⟨e,he⟩ := native_two_cusp_actual_core D M N hs x hx X
  have h := congrArg (fun mu : Measure (CorePoint (sourceParabolicAtWaist (x 0) (hx 0)))=>mu univ)
    he.map_eq
  rw [Measure.map_apply he.measurable MeasurableSet.univ,preimage_univ,
    coreArea_univ_eq] at h
  exact h.symm.trans (native_pants_area _)

theorem actual_SL_funnel_core_area (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    let := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two (x 0) (hx 0))
    let := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
    WP.Geometry.HyperbolicModel.OrbitSurface.area (twoParabolicSLGroup (2*Real.cosh (x 0/4)))
      (imageDomain (twoParabolicSLGroup (2*Real.cosh (x 0/4)))
        (CoreCover.coreDomain (sourceParabolicAtWaist (x 0) (hx 0)).val.group))=
      ENNReal.ofReal (2*Real.pi) := by
  let Gamma := sourceParabolicAtWaist (x 0) (hx 0)
  let l := literalWaistLift ⟨x 0,hx 0⟩
  let : DiscreteTopology l.group := by
    change DiscreteTopology (twoParabolicSLGroup (2*Real.cosh (x 0/4)))
    exact twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let : IsCancelSMul l.group ℍ := by
    change IsCancelSMul (twoParabolicSLGroup (2*Real.cosh (x 0/4))) ℍ
    exact twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let hG := WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift Gamma l
  have hm := WP.V5.Task2.CriticalMoving.Joint.liftForward_measurePreserving Gamma l hG
  have he := hm.measure_preimage (measurableSet_convexCoreRegion Gamma).nullMeasurableSet
  change WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
    ((WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Gamma l) ⁻¹' convexCoreRegion Gamma)=
      area Gamma (convexCoreRegion Gamma) at he
  rw [lift_core_preimage] at he
  exact he.trans (actual_funnel_coreArea D M N hs x hx X)

end WP.V5.Spectral.FunnelCoreAreaProof
