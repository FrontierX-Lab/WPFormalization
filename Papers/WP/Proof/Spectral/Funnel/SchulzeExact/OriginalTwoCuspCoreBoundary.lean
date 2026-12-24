import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalTwoCuspSpectrumContinuity
import Papers.WP.Proof.Critical.PantsClusterDomain
import Papers.WP.Proof.Geometry.SourceBorderedClassics.PrimitiveBoundary

/-! The sole boundary of the counted core is the actual marked primitive of length s. -/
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
open WP.External.ShortFillingGeometry WP.Critical.PantsCluster
open WP.V5.Stage1.BorderedClassics WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.CoreCover

private theorem boundary_length_of_wall (B : BorderedGeometry.{0, 0})
    (R : BoundaryRealization B) (s : ℝ)
    (h : (interior B.surface.domain).Nonempty ∧ ∃ a : PrimitiveAxis B.surface.Γ B.surface.domain,
      a.period = s ∧ a.axis 0 ∈ frontier B.surface.domain) :
    ∃ j, B.curves.length (R.curve j) = s := by
  obtain ⟨hne, a, ha, hm⟩ := h
  let β := B.curves.classOf a
  have hw : B.surface.project (a.axis 0) ∈ B.curves.trace β := by
    change B.surface.project (a.axis 0) ∈
      B.surface.project '' range (B.curves.representative (B.curves.classOf a)).axis
    rw [B.curves.trace_class]
    exact ⟨_, mem_range_self _, rfl⟩
  have hI : (intrinsicInterior B).Nonempty := hne.image _
  rcases source_primitive_interior_or_boundary B R hI β with hβ | ⟨j, hj⟩
  · exact False.elim (Set.disjoint_left.mp (intrinsic_interior_disjoint_boundary B)
      (hβ hw) ⟨_, hm, rfl⟩)
  · rw [← ha]
    exact ⟨j, (congrArg B.curves.length hj).trans (B.curves.period_class a)⟩

set_option maxHeartbeats 1800000 in
-- Transport the literal hyperbolic axis through the equality of the two core surface records.
theorem original_two_cusp_boundary_length (s : Waist) :
    ∃ R : BoundaryRealization (originalTwoCuspCore s),
      ∃ j, (originalTwoCuspCore s).curves.length (R.curve j) = s.val := by
  let Λ := sourceParabolicAtWaist s.val s.property
  let : IsCancelSMul (Deck Λ) ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let l := literalWaistLift s
  have hfg := sourceParabolicAtWaist_fg s.val s.property
  have hnc := sourceParabolicAtWaist_noncyclic s.val s.property
  let R := CoreDoubleSeam.coreBoundaryRealization (Deck Λ) l hfg hnc
  refine ⟨R, boundary_length_of_wall (originalTwoCuspCore s) R s.val ?_⟩
  have he : (originalTwoCuspCore s).surface = FGCore.coreSurface (Deck Λ) l hfg hnc :=
    CoreDoubleSeam.coreBorderedGeometry_surface (Deck Λ) l hfg hnc
  rw [he]
  let t : ℝ≥0 := ⟨s.val, s.property.le⟩
  let Γ := sourceGroup t
  let C := coreDomain (Deck Λ)
  let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free t
  let γ := originalWordEquiv t (markedUnitBlock true)
  obtain ⟨hh, i, hi, hp, hlen⟩ := exists_actual_marked_positive_waist_wall s
  obtain ⟨_, _, hwall⟩ := i.property
  let a := primitiveAxis Γ γ hh hp
  have hax (v : ℝ) : a.axis v ∈ frontier C := by
    apply hwall
    rw [← hi]
    exact mem_range_self v
  let b : PrimitiveAxis (DeckGroup Γ) C := {
    deck := a.deck
    axis := a.axis
    isometry := a.isometry
    period := a.period
    period_pos := a.period_pos
    translates := a.translates
    in_domain := fun v => (coreDomain_closed (Deck Λ)).closure_subset
      (frontier_subset_closure (hax v))
    primitive := a.primitive }
  exact ⟨(FGCore.Classical.finitelyGenerated_core_geometry (Deck Λ) l hfg hnc).1, b, hlen, hax 0⟩

end WP.V5.Spectral.SchulzeExact
