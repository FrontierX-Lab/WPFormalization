import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.K17SameSurfaceSupports
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.ActualLeaves
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingLocalizedPrefix

/-! The full closed two-cusp leaf and the open tube supporting its own K.17 trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w t

namespace WP.V5.Stage1.LiteralCutTransplant

open Set WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel FiniteCut WP.V5.Spectral WP.V5.Local.CoreSL
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.FunnelModes WP.V5.Spectral.HeckeScalarProof
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, t} G H} {AC : AmbientCurveCompatibility A T}
  {B : SourceBundle A AC.complete_domain}
  (W : ClassicalWPSource B) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (hs : WP.Stable g n) (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (z : Fin k → ℍ)

/-- The marked leaves and the same intrinsic tubes, including their noncompact cusp tails.
The image of each embedded tube is the open metric neighborhood of the entire closed piece. -/
def MovingPantsAtlas : Prop :=
  let l := sourceLift W g n hs X
  letI : DiscreteTopology l.group := sourceLift_discrete W g n hs X
  letI : IsCancelSMul l.group ℍ := sourceLift_free W g n hs X
  let B₀ := A.model g n X
  let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves l (physicalCut A X κ)
  let R := edgeGoodRadius g (cuspScale g n)
  let V (i : Fin k) := ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) R
  let σ := sourceIsometry B₀.surface (AC.complete_domain g n X) l
  ∃ leaf : Fin k → Fin (T.cut o).components,
    (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
    (∀ i, ∃ U : Finset (Fin n), H.planarSide (κ i) = some U ∧ U.card = 2) ∧
    Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => R)) ∧
    ∀ i,
      let D := (Cuts.cut o X κ hκ).piece (leaf i)
      sourceImage B₀ (AC.complete_domain g n X) l F (z i) =
        D.point '' intrinsicInterior D.model ∧
      Function.Injective D.point ∧
      D.point '' intrinsicBoundary D.model = B₀.curves.trace (A.primitiveEquiv g n X (κ i)) ∧
      coreImage l.group F (z i) ⊆ coreNeighborhood l.group F (z i) R ∧
      Topology.IsOpenEmbedding (fun q : coreNeighborhood l.group F (z i) R =>
        ambientMap l.group F (z i) q.val) ∧
      σ '' V i = {p | Metric.infDist p (range D.point) < R} ∧ range D.point ⊆ σ '' V i

set_option maxHeartbeats 2000000 in
-- The domain and the actual closed piece live on two isometric quotient presentations.
/-- Recover the whole original pants piece from the chamber used for transplantation. -/
theorem moving_pants_atlas_of_isolated
    (hg : 1 ≤ g) (hc : 0 < cuspScale g n)
    (leaf : Fin k → Fin (T.cut o).components)
    (hLeaf : ∀ i, PantsLeafData (T.cut o) i (leaf i)) :
    let l := sourceLift W g n hs X
    letI : DiscreteTopology l.group := sourceLift_discrete W g n hs X
    letI : IsCancelSMul l.group ℍ := sourceLift_free W g n hs X
    let B₀ := A.model g n X
    let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves l (physicalCut A X κ)
    (∀ i, z i ∈ cutOpen l.group F) →
    (∀ i, sourceImage B₀ (AC.complete_domain g n X) l F (z i) =
      ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
    Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z
      (fun _ => edgeGoodRadius g (cuspScale g n))) →
    MovingPantsAtlas (AC := AC) W Cuts hs o X κ hκ z := by
  intro l B₀ F hz hImage hJoint
  let : DiscreteTopology l.group := sourceLift_discrete W g n hs X
  let : IsCancelSMul l.group ℍ := sourceLift_free W g n hs X
  let R := edgeGoodRadius g (cuspScale g n)
  have hR : 0 < R := add_pos_of_nonneg_of_pos
    (add_nonneg (div_nonneg (by positivity) hc.le) (inv_nonneg.mpr hc.le)) zero_lt_one
  refine ⟨leaf, hLeaf, moving_original_marked_pants_planar_sides X T hg o κ hκ leaf hLeaf,
    hJoint, ?_⟩
  intro i
  have hInj := ((joint_projection_injective_iff l.group (fun _ => F) z (fun _ => R)).mp
    hJoint).1 i
  have hTube := source_original_pants_neighborhood_eq_metric_radius T AC Cuts g n k o X κ hκ
    l (leaf i) (z i) (hz i) (hImage i) R
  refine ⟨hImage i, actual_pants_leaf_point_injective A T AC Cuts o X κ hκ i (leaf i) (hLeaf i),
    actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hLeaf i,
    coreImage_subset_neighborhood l.group F (z i) R hR, ?_, hTube, ?_⟩
  · exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((ambientMap_continuous l.group F (z i)).comp continuous_subtype_val)
      (fun a b he => Subtype.ext (hInj a.property b.property he))
      ((ambientMap_open l.group F (z i)).comp
        (coreNeighborhood_open l.group F (z i) R).isOpenMap_subtype_val)
  · exact Set.Subset.trans (fun p hp => show Metric.infDist p
        (range ((Cuts.cut o X κ hκ).piece (leaf i)).point) < R by
      rw [Metric.infDist_zero_of_mem hp]
      exact hR) hTube.ge

end WP.V5.Stage1.LiteralCutTransplant
