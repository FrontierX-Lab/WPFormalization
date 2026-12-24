import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.SourceFull
import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsSourcePoint
import Papers.WP.Proof.Spectral.Funnel.Energy.LiteralWaistLift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.OrientedFunnel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Spectral.NativeActualCoreProof
open WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane

lemma actual_funnel_free (s : Waist) : IsCancelSMul (actualFunnelGroup s) ℍ :=
  twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- ALL actual SL primitive classes below EVERY real cutoff, derived from
SAME native pantsPoint/primitive equivalence. No finite-area assertion is
made for the infinite-area full funnel; no finiteness field is supplied. -/
theorem source_funnel_short_finite (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (s : Waist) (T : ℝ) :
    let := actual_funnel_free s
    {a : Classes.Primitive (actualFunnelGroup s) |
      Classes.length (actualFunnelGroup s) a≤T}.Finite := by
  let := actual_funnel_free s
  let x : Fin 1→ℝ := fun _=>s.val
  have hx : ∀i,0<x i := fun _=>s.property
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨rho,_hρ⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  obtain ⟨C,hC,_⟩ := marked_two_cusp_conjugacy _ _ (W0.typeData 0 3 hs).pants x hx rho
  let l := literalWaistLift s
  let : IsCancelSMul l.group ℍ := actual_funnel_free s
  have h := actual_SL_short_finite (nativeAt D M 0 2 1 hs x hx rho).model.curves
    (N.core 0 2 1 hs x hx rho) C hC l T
  exact h
end WP.V5.Spectral.OrientedFunnel
