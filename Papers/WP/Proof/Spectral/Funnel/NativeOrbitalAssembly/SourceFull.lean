import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.Catalogue
import Papers.WP.Proof.Spectral.Funnel.NativeActualCore.NativeSourceSurjectivity
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspConjugacy
import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup
import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.NativeFullAssembly
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Spectral.NativeActualCoreProof
open WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {W0 : ClassicalWPSource B0}

/-- Every original native0,2,1 point has the full literal F_s primitive orbital
functional. This follows from SAME source representatives, genuine marked
conjugacy, and the complete existing primitive-axis bijection. It has no
FullFilling/eta/expected trace premise or conclusion. -/
theorem source_native_full_orbital_eq_model (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) (f : ℝ→ℝ) (T : ℝ) :
    nativeFullOrbital (M.realize 0 2 1 hs x hx X).model.curves f T=
      actualSLFullOrbital (actualFunnelGroup ⟨x 0,hx 0⟩) f T := by
  obtain ⟨rho,rfl⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  obtain ⟨C,hC,_⟩ := marked_two_cusp_conjugacy _ _ (W0.typeData 0 3 hs).pants x hx rho
  let l := sourceCoherentLiftAtWaist (x 0) (hx 0)
  have hfree : IsCancelSMul l.group ℍ := by
    dsimp only [l]
    rw [sourceCoherentLiftAtWaist_group]
    exact twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let := hfree
  have h := native_full_orbital_eq_SL (nativeAt D M 0 2 1 hs x hx rho).model.curves
    (N.core 0 2 1 hs x hx rho) C hC l f T
  simpa only [nativeAt,l,sourceCoherentLiftAtWaist_group,actualFunnelGroup] using h

end WP.V5.Spectral.NativeFullAssembly
