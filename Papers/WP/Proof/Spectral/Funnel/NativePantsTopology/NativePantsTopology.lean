import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.ActualCorePantsTopology
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.NativeSourcePantsChart
import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsSourcePoint

/-! Genuine OWN native HP for EVERY original source point,including the
already constructed pure empty-FN pantsPoint. No new source field/instance. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.NativePantsTopologyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.External.PantsCluster WP.V5.Spectral
open WP.V5.Spectral.NativePantsBoundaryProof

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

theorem native_two_cusp_hasPantsTopology (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    HasPantsTopology (M.realize 0 2 1 hs x hx X).model := by
  obtain ⟨physical,_,_,hiff⟩ := native_two_cusp_pants_boundary_reduction D M N hs x hx X
  exact hiff.mpr (WP.Topology.Classical.retained_standard_pants_boundary_chart physical)

theorem native_pantsPoint_hasPantsTopology (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i) :
    let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs)
      (carrierBoundaryLengths 2 x) (carrier_lengths_nonnegative 2 x hx)
    HasPantsTopology (M.realize 0 2 1 hs x hx X).model :=
  native_two_cusp_hasPantsTopology D M N hs x hx
    (PantsDiracProof.pantsPoint (D.typeSource 0 3 hs)
      (carrierBoundaryLengths 2 x) (carrier_lengths_nonnegative 2 x hx))

end WP.V5.Spectral.NativePantsTopologyProof
