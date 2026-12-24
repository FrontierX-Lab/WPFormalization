import Papers.WP.Proof.Local.BoundaryWords.Hull
import Papers.WP.Proof.Local.BoundaryWords.LiftPartition
import Papers.WP.Proof.Local.BoundaryWords.PointComponents
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (hf : OrbitSurface.area Delta univ ≠ ⊤) (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : ℍ) (hz : z ∈ cutOpen Delta F)
local notation "B" => OriginalBD.borderedGeometry Delta F z hz hf hs hd

/-- Whole exact closed-core/interior hull criterion for a finite ACTUAL
geodesic graph on the genuine native cut core. Boundary-only components are
excluded by the proved real cut-line hull lemma, not by a hypothesis. -/
theorem finiteCut_graph_hull_iff_interior (G : Finset (B).curves.Primitive) :
    graphHullFillsDomain (B).surface (carrier B G) ↔
      ∃ p ∈ interior (B).surface.domain ∩ (B).surface.project ⁻¹' carrier B G,
        closedGeodesicHull (connectedComponentIn
          (interior (B).surface.domain ∩ (B).surface.project ⁻¹' carrier B G) p)=(B).surface.domain := by
  rw [graphHullFillsDomain_iff_point]
  constructor
  · rintro ⟨p,hp,hHull⟩
    have hpI : p ∈ interior (B).surface.domain := by
      rcases upstairs_component_interior_or_frontier B G p hp with hi | hb
      · exact hi (mem_connectedComponentIn hp)
      · exact False.elim (preconnected_frontier_hull_ne_domain Delta F hs hd z hz
          (connectedComponentIn (upstairsGraph (B).surface (carrier B G)) p) hb
          isPreconnected_connectedComponentIn ⟨p,mem_connectedComponentIn hp⟩ hHull)
    refine ⟨p,⟨hpI,hp.2⟩,?_⟩
    rwa [←upstairs_component_eq_interior B G p hp hpI]
  · rintro ⟨p,hp,hHull⟩
    have hpU : p ∈ upstairsGraph (B).surface (carrier B G) := ⟨interior_subset hp.1,hp.2⟩
    refine ⟨p,hpU,?_⟩
    rwa [upstairs_component_eq_interior B G p hpU hp.1]

end WP.V5.Local.BoundaryWords
