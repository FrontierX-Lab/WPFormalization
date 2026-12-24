import Papers.WP.Proof.Geometry.ActualBoundaryCylinder.Classes
import Papers.WP.Proof.Spectral.CarrierFillingRegions.Plane
import Papers.WP.Proof.External.BorderedGeodesicClassics
import Papers.WP.Proof.Critical.PantsClusterDomain

/-! OWN reduction of the actual FullFilling complement for a disjoint
interior primitive to the ONLY remaining proper-cusp cylinder alternative.
The actual ordinary BLS/PP source is applied with derived interior nonempty.
No generic whole-cylinder cusp exclusion or filling/support equality is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u v
namespace WP.V5.Stage1.BoundaryCylinder
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster
open WP.V5.Stage1.CarrierFillingRegions

/-- A primitive with its whole trace in the intrinsic interior cannot lie
in a FullFilling boundary cylinder. All actual boundary slots are tested. -/
theorem interior_primitive_not_in_boundary_cylinder (B:BorderedGeometry.{u,v})
    (R:BoundaryRealization B)
    (LS:BorderedLoopStraighteningClassics B R) (PP:BorderedPeripheralClassics B R)
    (delta:B.curves.Primitive) (hI:B.curves.trace delta⊆intrinsicInterior B)
    (C:Set B.surface.Point) (hC:IsBoundaryFillingCylinder B R C) :
    ¬B.curves.trace delta⊆C := by
  intro hd
  obtain ⟨j,hj⟩:=primitive_in_boundary_filling_cylinder B R LS PP C hC delta hd
  let p:=curveParam B delta 0
  have hp:p∈B.curves.trace delta:=⟨_,mem_range_self 0,rfl⟩
  have hpb:p∈intrinsicBoundary B:=by
    rw [←R.cover]
    apply mem_iUnion.mpr
    exact ⟨j,hj ▸ hp⟩
  exact Set.disjoint_left.mp (intrinsic_interior_disjoint_boundary B) (hI hp) hpb

/-- Genuine OWN step toward the reverse filling/support dictionary. For a
FullFilling beta, every disjoint interior primitive delta has its ENTIRE
trace in a WHOLE proper-cusp-cylinder complementary component. Disk and
boundary-cylinder alternatives are really excluded, not simply discarded.
No claim puts delta into the SOME cusp tail occurring in that definition. -/
theorem fullFilling_disjoint_interior_forces_cusp (B:BorderedGeometry.{u,v})
    (R:BoundaryRealization B) (beta delta:B.curves.Primitive)
    (hfill:FullFilling B R beta)
    (hdisj:Disjoint (B.curves.trace delta) (B.curves.trace beta))
    (hI:B.curves.trace delta⊆intrinsicInterior B) :
    ∃p∈B.curves.trace delta,
      B.curves.trace delta⊆curveComplementComponent B beta p ∧
      IsCuspFillingCylinder B (curveComplementComponent B beta p) := by
  let p:=curveParam B delta 0
  have hp:p∈B.curves.trace delta:=⟨_,mem_range_self 0,rfl⟩
  have hpb:p∉B.curves.trace beta:=fun h=>Set.disjoint_left.mp hdisj hp h
  have hsub:B.curves.trace delta⊆(B.curves.trace beta)ᶜ:=
    fun _ h hbeta=>Set.disjoint_left.mp hdisj h hbeta
  have hc:B.curves.trace delta⊆curveComplementComponent B beta p:=
    (primitive_trace_preconnected B delta).subset_connectedComponentIn hp hsub
  have hi:(intrinsicInterior B).Nonempty:=⟨p,hI hp⟩
  obtain ⟨_BC,⟨LS⟩,⟨PP⟩⟩:=WP.Geometry.Classical.bordered_geodesic_classics B R hi
  refine ⟨p,hp,hc,?_⟩
  rcases hfill p hpb with hplane|hboundary|hcusp
  · obtain ⟨e⟩:=hplane
    have hpos:(primitiveLoop B delta).PositiveHomotopyLength:=
      ⟨B.curves.length delta,(B.curves.representative delta).period_pos,
        fun g hg=>LS.length_minimal delta g hg⟩
    apply False.elim
    apply positive_loop_not_contained_plane (primitiveLoop B delta) hpos _ e
    rwa [primitiveLoop_trace]
  · exact False.elim (interior_primitive_not_in_boundary_cylinder B R LS PP delta hI _ hboundary hc)
  · exact hcusp

end WP.V5.Stage1.BoundaryCylinder
