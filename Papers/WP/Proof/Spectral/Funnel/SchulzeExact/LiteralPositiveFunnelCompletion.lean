import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOneFunnelCompletion
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPositiveCoreTopology
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! The original positive-waist quotient is the complete three-ended
pants, obtained from its own core and full attached boundary cylinder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Stage1
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelWaistBorel WP.External.PantsCluster
open WP.Geometry.HyperbolicModel ConvexDomain WP.Geometry.HyperbolicCusps

/-- Actual complete topology for every strictly positive waist of the
literal original source group. -/
theorem literal_positive_pants_topology (s : Waist) :
    Nonempty (OrbitSurface (sourceParabolicAtWaist s.val s.property) ≃ₜ PantsInterior) := by
  let Λ := sourceParabolicAtWaist s.val s.property
  let l := literalWaistLift s
  let Γ := l.group
  let C := CoreCover.coreDomain (Deck Λ)
  let : IsCancelSMul (Deck Λ) ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let : DiscreteTopology Γ := CoherentLift.lift_discrete (Deck Λ) l
  let : IsCancelSMul Γ ℍ := CoherentLift.lift_free (Deck Λ) l
  let hfg := sourceParabolicAtWaist_fg s.val s.property
  let hnc := sourceParabolicAtWaist_noncyclic s.val s.property
  let hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Λ) l hfg hnc
  let o := hGeo.1.choose
  let ho := hGeo.1.choose_spec
  let hi := FGCore.core_invariant (Deck Λ) l
  let hc := CoreCover.coreDomain_closed (Deck Λ)
  let hconv := CoreCover.coreDomain_convex (Deck Λ)
  let hg := hGeo.2.1
  let hB := CompactCoreBoundary.core_boundary_compact (Deck Λ) l hfg hnc
  let hf := hGeo.2.2.1
  let B := CoreDoubleSeam.borderedGeometry Γ C hi hc hconv hg o ho hB hf
  obtain ⟨hEuler, _, _, _, hCusp, hOne⟩ := literal_positive_core_exact_topological_type s
  have hEuler' : B.negativeEuler = 1 := hEuler
  have hBoundary : Nat.card (BoundaryPrimitiveClass Γ C) = 1 := by
    exact (Nat.card_congr (CompactCoreBoundary.boundaryComponentsEquivPrimitive_of_boundaryCompact
      Γ C hi hc hg hB)).symm.trans hOne
  have hArea : OrbitSurface.area Γ (imageDomain Γ C) = ENNReal.ofReal (2 * Real.pi) := by
    rw [← canonicalArea_univ Γ C hi hc]
    change (ConvexDomain.quotientSurface Γ C hi hc hconv ⟨o,ho⟩ hg hf).area univ = _
    rw [← CoreDoubleSeam.borderedGeometry_surface Γ C hi hc hconv hg o ho hB hf]
    change B.surface.area univ = _
    simp [B.gauss_bonnet, hEuler']
  have hPants : HasPantsTopology B :=
    WP.V5.Spectral.NativePantsTopologyProof.actual_core_hasPantsTopology Γ C hi hc hconv
      hg o ho hB hf hCusp hBoundary hArea
  obtain ⟨E⟩ := actual_complete_one_funnel_pants_of_core_topology Γ C hi hc hconv hg o ho hB hf
    hOne hPants
  exact ⟨(WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Λ l).symm.trans E⟩

end WP.V5.Spectral.SchulzeExact
