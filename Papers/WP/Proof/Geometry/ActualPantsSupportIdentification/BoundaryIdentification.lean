import Papers.WP.Proof.Critical.PantsClusterSupportIdentification
import Papers.WP.Proof.Critical.ShortConfigurationIntrinsicSimpleLift
import Papers.WP.Proof.Local.CutSimplicity.Classical

/-! OWN identification of every actual frontier class of a contained piece
inside a genuine one-boundary pants. Containment is explicit in this helper;
the actual singleton producer supplies it by the proved support minimality.
No group identity, single-trace pi1-surjectivity, or filling is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.PantsSupport
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration

/-- A boundary of a genuinely contained open geodesic piece is the actual
pants waist. The proof excludes crossing by the existing normal boundary
geometry and classifies an interior simple lift by the proved pants theorem.
All formal boundary slots of Q remain separately quantified. -/
theorem contained_boundary_eq_waist (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (P Q : IntrinsicPiece B)
    (DP : IntrinsicRegionData B P) (DQ : IntrinsicRegionData B Q)
    (hp : HasPantsTopology P.model) (hb : P.model.boundaries = 1)
    (BC : PrimitiveBoundaryClassics P.model P.boundary)
    (LS : BorderedLoopStraighteningClassics P.model P.boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : BorderedPeripheralClassics P.model P.boundary)
    (hsub : Q.point '' intrinsicInterior Q.model ⊆ P.point '' intrinsicInterior P.model)
    (j : Fin P.model.boundaries) (i : Fin Q.model.boundaries) :
    Q.primitiveProjection (Q.boundary.curve i) =
      P.primitiveProjection (P.boundary.curve j) := by
  classical
  let a := P.primitiveProjection (P.boundary.curve j)
  let d := Q.primitiveProjection (Q.boundary.curve i)
  have hfP : frontier (P.point '' intrinsicInterior P.model) = B.curves.trace a :=
    intrinsic_single_boundary_frontier P DP hb j
  have hdF : B.curves.trace d ⊆ frontier (Q.point '' intrinsicInterior Q.model) := by
    rw [DQ.frontier_image]
    exact Set.subset_iUnion (fun k => B.curves.trace (Q.primitiveProjection (Q.boundary.curve k))) i
  by_cases hda : d = a
  · exact hda
  have had : a ≠ d := Ne.symm hda
  have hdis : Disjoint (B.curves.trace a) (B.curves.trace d) := by
    apply Set.disjoint_left.mpr
    intro p hpa hpd
    obtain ⟨q, hqa, hqQ⟩ :=
      WP.V5.Local.CutSimplicity.Classical.ambient_boundary_crossing B hc Q DQ a i had
        ⟨p,hpa,hpd⟩
    have hqF : q ∈ frontier (P.point '' intrinsicInterior P.model) := hfP.symm ▸ hqa
    exact hqF.2 (P.image_open.interior_eq.symm ▸ hsub hqQ)
  have hdP : B.curves.trace d ⊆ P.point '' intrinsicInterior P.model := by
    intro p hpd
    have hcl : p ∈ closure (P.point '' intrinsicInterior P.model) :=
      closure_mono hsub (hdF hpd).1
    by_contra hn
    have hpf : p ∈ frontier (P.point '' intrinsicInterior P.model) := by
      rw [frontier, P.image_open.interior_eq]
      exact ⟨hcl,hn⟩
    exact Set.disjoint_left.mp hdis (hfP ▸ hpf) hpd
  obtain ⟨b,hbd⟩ := P.lift_interior d hdP
  have hsimple : SimpleTrace P.model b :=
    intrinsicPiece_simple_of_projection_simple P b (hbd.symm ▸ Q.boundary_simple i)
  have hbwaist := (actual_pants_simple_iff_boundary P.model hp P.boundary hb BC LS J PC PP b j).mp hsimple
  exact (hbd.symm.trans (congrArg P.primitiveProjection hbwaist))

end WP.V5.Stage1.PantsSupport
