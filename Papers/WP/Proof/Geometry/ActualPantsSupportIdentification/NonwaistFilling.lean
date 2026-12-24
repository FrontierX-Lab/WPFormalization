import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.ActualSingleton
import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.FillingTransport
import Papers.WP.Proof.Geometry.ActualPrimitiveTraceFilling.ActualSingleCurve
import Papers.WP.Proof.External.IntrinsicCompletionClassics

/-! OWN nonwaist filling on a genuine actual pants embedded as an intrinsic
piece of its complete finite-area ambient surface. The actual singleton
network, monodromy support, whole-image equality, completion, and full filling
transport are all supplied in the proof. No single-trace pi1 surjection into
the pants, identity of groups, or desired filling assertion is an assumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsSupport
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortFullFillingGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.PrimitiveNetwork

/-- Every primitive other than the actual waist fully fills this SAME actual
pants. The boundary-aware HP and the existing generic ordinary geodesic/planar
interfaces are explicit normal parameters. The double or finite-cut factory
must supply the actual P; numerical (0,2,1) labels alone do not do so. -/
theorem actual_pants_nonwaist_fullFilling (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (P : IntrinsicPiece B) (DP : IntrinsicRegionData B P) (BD : IntrinsicBoundaryData B P)
    (hp : HasPantsTopology P.model) (hb : P.model.boundaries = 1)
    (BC : PrimitiveBoundaryClassics P.model P.boundary)
    (LS : BorderedLoopStraighteningClassics P.model P.boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : BorderedPeripheralClassics P.model P.boundary)
    (g : P.model.curves.Primitive) (j : Fin P.model.boundaries)
    (hne : g ≠ P.boundary.curve j) : FullFilling P.model P.boundary g := by
  classical
  have hi : P.model.curves.trace g ⊆ intrinsicInterior P.model := by
    rcases BC.interior_or_boundary g with hi | ⟨i,he⟩
    · exact hi
    · have hij : i = j := by apply Fin.ext; have h1 := i.isLt; have h2 := j.isLt; omega
      exact False.elim (hne (he.symm.trans (congrArg P.boundary.curve hij)))
  let a := P.primitiveProjection g
  have hcont : B.curves.trace a ⊆ P.point '' intrinsicInterior P.model :=
    intrinsicPiece_trace_subset_interior_image P g hi
  have hns : ¬ SimpleTrace B a := by
    intro hs
    apply hne
    exact (actual_pants_simple_iff_boundary P.model hp P.boundary hb BC LS J PC PP g j).mp
      (intrinsicPiece_simple_of_projection_simple P g hs)
  let S := actualNonsimpleSupport B hc l a hns
  obtain ⟨b,hba,hbi,hbf⟩ := WP.V5.Stage1.PrimitiveFilling.actual_nonsimple_support_fills_clause
    B hc l a hns
  have him : S.piece.point '' intrinsicInterior S.piece.model =
      P.point '' intrinsicInterior P.model :=
    actual_singleton_open_image_eq B hc l P DP BD hp hb BC LS J PC PP a hns hcont
  have hnon : (intrinsicInterior S.piece.model).Nonempty :=
    (WP.Critical.PantsCluster.primitive_trace_nonempty S.piece.model b).mono hbi
  obtain ⟨e⟩ := WP.Geometry.Classical.same_image_intrinsic_completion B hc S.piece P
    S.region S.boundary DP BD hnon him
  have htrace : e.point '' S.piece.model.curves.trace b = P.model.curves.trace g :=
    completion_trace e b g hbi hi hba
  exact fullFilling_of_homeomorph_trace e.point.toHomeomorph S.piece.boundary P.boundary
    (WP.V5.Stage1.IntrinsicCompletion.slotEquiv e)
    (WP.V5.Stage1.IntrinsicCompletion.slotEquiv_trace e) b g htrace hbf

end WP.V5.Stage1.PantsSupport
