import Papers.WP.Proof.Local.AnnularHull.NoInterior
import Papers.WP.Proof.Local.CoreSL.TraceCut
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple
import Papers.WP.Proof.Local.GraphOrbits.ClusterComponents

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.AnnularHull
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

/-- An original simple primitive geodesic cannot have a two-dimensional
lifted connected hull. The SAME GIVEN coherent lift is used, with true class
simplicity and literal upstairs trace transport; no fresh spin is chosen. -/
theorem original_simple_hull_interior_empty (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (gamma : B.curves.Primitive) (hSimple : SimpleTrace B gamma)
    (A : Set ℍ) (hA : A ⊆ B.surface.project ⁻¹' B.curves.trace gamma)
    (hConnected : IsPreconnected A) (hNonempty : A.Nonempty) :
    interior (closedGeodesicHull A)=∅ := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let q := primitiveEquiv B.surface hc B.curves l gamma
  have hs : ∀ c ∈ ({q} : Finset (Classes.Primitive l.group)),
      Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)) := by
    intro c hcCut
    rw [Finset.mem_singleton] at hcCut
    subst c
    exact (primitiveEquiv_simpleTrace_iff B hc l gamma).mp hSimple
  have hd : ∀ c ∈ ({q} : Finset (Classes.Primitive l.group)),
      ∀ d ∈ ({q} : Finset (Classes.Primitive l.group)), c ≠ d →
        Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
    intro c hc d hd hne
    rw [Finset.mem_singleton] at hc hd
    exact False.elim (hne (hc.trans hd.symm))
  have hpre : upstairsCut l.group {q}=B.surface.project ⁻¹' B.curves.trace gamma := by
    simpa [cutClasses] using upstairsCut_eq B.surface hc B.curves l {gamma}
  exact preconnected_cut_hull_interior_empty l.group {q} hs hd A
    (fun _ hx => hpre.symm.subset (hA hx)) hConnected hNonempty

/-- The WHOLE original graph component at a point of an actual singleton
simple cluster has hull with empty interior. All finite-family indices and
physical traces are retained. -/
theorem annular_cluster_component_hull_empty (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (gamma : Fin r → B.curves.Primitive)
    (c : WP.Critical.ShortConfiguration.CurveCluster B gamma)
    (a : B.curves.Primitive)
    (hCluster : WP.Critical.ShortConfiguration.clusterPrimitives B gamma c={a})
    (hSimple : SimpleTrace B a) (p : ℍ)
    (hp : p ∈ B.surface.project ⁻¹' carrier B (WP.Critical.ShortConfiguration.clusterPrimitives B gamma c)) :
    interior (closedGeodesicHull
      (connectedComponentIn (B.surface.project ⁻¹' ⋃ i, B.curves.trace (gamma i)) p))=∅ := by
  rw [WP.V5.Local.GraphOrbits.trace_cluster_component_eq B hc gamma c p hp]
  apply original_simple_hull_interior_empty B hc l a hSimple _ _
    isPreconnected_connectedComponentIn ⟨p,mem_connectedComponentIn hp⟩
  intro z hz
  have hzg := connectedComponentIn_subset _ _ hz
  simpa only [hCluster,carrier,Finset.mem_singleton,Set.iUnion_iUnion_eq_left] using hzg

end WP.V5.Local.AnnularHull
