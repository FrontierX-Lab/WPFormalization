import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.CorePartition
import Papers.WP.Proof.External.BorderedGeodesicClassics

/-! Ordinary geodesic input applied to the actual doubled core, with
its intrinsic interior point supplied by the physical core. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace WP.V5.Spectral.NativeFullAssembly

open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.ShortFillingGeometry WP.V5.Stage1 WP.V5.Local
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving.Next

theorem literal_core_geodesic_background (s : Waist) : CoreGeodesicBackground s := by
  unfold CoreGeodesicBackground
  dsimp only
  intro hi hc hconv hgeo o ho hB hf
  let Γ := sourceParabolicAtWaist s.val s.property
  let l := literalWaistLift s
  let K := CoreCover.coreDomain Γ.val.group
  let : DiscreteTopology l.group := twoParabolicSLGroup_discrete _
    (source_waist_parameter_gt_two s.val s.property)
  let : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _
    (source_waist_parameter_gt_two s.val s.property)
  let BR := CoreDoubleSeam.borderedGeometry l.group K hi hc hconv hgeo o ho hB hf
  let RR := CoreDoubleSeam.boundaryRealization l.group K hi hc hconv hgeo o ho hB hf
  have hI : (intrinsicInterior BR).Nonempty := by
    refine ⟨BR.surface.project o, o, ?_, rfl⟩
    have hdom : BR.surface.domain = K :=
      congrArg (fun S => S.domain) (CoreDoubleSeam.borderedGeometry_surface
        l.group K hi hc hconv hgeo o ho hB hf)
    rw [hdom]
    exact ho
  obtain ⟨hPrimitive, ⟨hS⟩, ⟨hP⟩⟩ := WP.Geometry.Classical.bordered_geodesic_classics BR RR hI
  exact ⟨hPrimitive, hS, hP⟩

end WP.V5.Spectral.NativeFullAssembly
