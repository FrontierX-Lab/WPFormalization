import Papers.WP.Proof.Local.BoundaryWords.FrontierLines
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Papers.WP.Proof.Local.CoreCover.CoreHull

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Local.BoundaryWords
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.External.ShortSupportingPieceGeometry

/-- A whole actual hyperbolic line is genuinely convex for the SAME
isometric-line predicate used in the Nielsen hull definition. -/
lemma normalizedLine_geodesicallyConvex (P : SL(2,ℝ)) :
    geodesicallyConvex (range (conjugateAxis P)) := by
  intro a ha s t hs ht r hr
  have hbt : Wbtw ℝ s r t := mem_segment_iff_wbtw.mp
    (show r ∈ segment ℝ s t by simpa only [segment_eq_uIcc] using hr)
  have he : dist (a s) (a r)+dist (a r) (a t)=dist (a s) (a t) := by
    simpa only [ha.dist_eq] using dist_add_dist_eq_iff.mpr hbt
  obtain ⟨u,v,_hu,_hv,huv,hK⟩ := metric_between_mem_klein_segment _ _ _ he
  apply (boundaryAxisAffine_zero_iff P _).mp
  rw [←hK,cut_affine_combo P _ _ u v huv,
    (boundaryAxisAffine_zero_iff P _).mpr hs,(boundaryAxisAffine_zero_iff P _).mpr ht]
  simp

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : ℍ) (hz : z ∈ cutOpen Delta F)

include hs hd hz

/-- Boundary-contained genuine graph components cannot acquire an interior
by taking the actual closed geodesic hull. This is a proved geometric leaf,
not a paper support equivalence or an assumed tuple exclusion field. -/
theorem preconnected_frontier_hull_subset
    (A : Set ℍ) (hA : A ⊆ frontier (pieceDomain Delta F z))
    (hConnected : IsPreconnected A) (hNonempty : A.Nonempty) :
    closedGeodesicHull A ⊆ frontier (pieceDomain Delta F z) := by
  obtain ⟨c,hc,gamma,hSub,hFront⟩ := preconnected_frontier_subset_line Delta F hs hd z hz
    A hA hConnected hNonempty
  apply Subset.trans _ hFront
  apply CoreCover.hull_minimal A _ (axisLift_closed Delta c gamma) _ hSub
  rw [axisLift_eq_normalized]
  exact normalizedLine_geodesicallyConvex _

/-- A connected graph living only on the real boundary cannot fill the real
native core. Native core interior nonemptiness is a proved cut fact. -/
theorem preconnected_frontier_hull_ne_domain
    (A : Set ℍ) (hA : A ⊆ frontier (pieceDomain Delta F z))
    (hConnected : IsPreconnected A) (hNonempty : A.Nonempty) :
    closedGeodesicHull A ≠ pieceDomain Delta F z := by
  intro he
  have hHull := preconnected_frontier_hull_subset Delta F hs hd z hz A hA hConnected hNonempty
  rw [he] at hHull
  obtain ⟨x,hx⟩ := pieceDomain_interior_nonempty Delta F z hz
  exact (hHull (interior_subset hx)).2 hx

end WP.V5.Local.BoundaryWords
