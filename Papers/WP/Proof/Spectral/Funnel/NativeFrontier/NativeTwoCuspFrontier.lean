import Papers.WP.Proof.Spectral.Funnel.NativeFrontier.SingleNativeCuff
import Papers.WP.Proof.Spectral.Funnel.NativeActualCore.NativeSourceSurjectivity
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspConjugacy
import Papers.WP.Proof.Spectral.Funnel.Energy.LiteralWaistLift
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.StrongClassical
import Papers.WP.Proof.Spectral.Funnel.PingPong.FinitelyGeneratedParabolicGroup

/-! The same original native021 source proves existence of an actual
physical-waist primitive whose trace is the WHOLE literal core frontier. -/
noncomputable section
set_option autoImplicit false
universe u v w
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.MarkedTwoCuspProof
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

theorem native_two_cusp_full_frontier (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    ∃ c : Classes.Primitive (twoParabolicSLGroup (2*Real.cosh (x 0/4))),
      Classes.length (twoParabolicSLGroup (2*Real.cosh (x 0/4))) c=x 0 ∧
      Classes.trace (twoParabolicSLGroup (2*Real.cosh (x 0/4))) c=
        frontier (imageDomain (twoParabolicSLGroup (2*Real.cosh (x 0/4)))
          (CoreCover.coreDomain (sourceParabolicAtWaist (x 0) (hx 0)).val.group)) := by
  obtain ⟨rho,rfl⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  obtain ⟨C,hC,_⟩ := marked_two_cusp_conjugacy _ _ (W0.typeData 0 3 hs).pants x hx rho
  let CS := N.core 0 2 1 hs x hx rho
  let l := literalWaistLift ⟨x 0,hx 0⟩
  let : IsCancelSMul l.group ℍ := by
    change IsCancelSMul (twoParabolicSLGroup (2*Real.cosh (x 0/4))) ℍ
    exact twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  exact ⟨actualSingleCuff _ CS C hC l,actualSingleCuff_length _ CS C hC l,
    actualSingleCuff_trace_frontier _ CS C hC l⟩

/-- The actual full boundary-class count, derived from the complete
native frontier identity and the already approved GENERIC FG-core geometry. -/
theorem native_two_cusp_boundaryClass_card (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    Nat.card (WP.Geometry.HyperbolicModel.ConvexDomain.BoundaryPrimitiveClass
      (twoParabolicSLGroup (2*Real.cosh (x 0/4)))
      (CoreCover.coreDomain (sourceParabolicAtWaist (x 0) (hx 0)).val.group))=1 := by
  obtain ⟨c,_hc,hc⟩ := native_two_cusp_full_frontier D M N hs x hx X
  let Gamma := sourceParabolicAtWaist (x 0) (hx 0)
  let l := literalWaistLift ⟨x 0,hx 0⟩
  let : IsCancelSMul Gamma.val.group ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let : DiscreteTopology l.group := by
    change DiscreteTopology (twoParabolicSLGroup (2*Real.cosh (x 0/4)))
    exact twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let : IsCancelSMul l.group ℍ := by
    change IsCancelSMul (twoParabolicSLGroup (2*Real.cosh (x 0/4))) ℍ
    exact twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  have hgeo := (WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry
    Gamma.val.group l (sourceParabolicAtWaist_fg (x 0) (hx 0))
    (sourceParabolicAtWaist_noncyclic (x 0) (hx 0))).2.1
  exact boundary_class_card_one_of_full_trace l.group (CoreCover.coreDomain Gamma.val.group)
    (WP.V5.Spectral.NativeCorePI1Proof.lift_core_invariant Gamma l) hgeo c hc

end WP.V5.Spectral.NativeCoreFrontierProof
