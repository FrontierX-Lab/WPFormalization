import Papers.WP.Proof.Local.FilledComponent.SourceCutAvoidance

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.FilledComponent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.WordClusters
open WP.V5.Local.ClusterHulls WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

/-- The quotient-indexed actual component fiber is the usual maximal
preconnected component of the same literal open set. -/
theorem componentRegion_eq_componentIn (Gamma : SurfaceGroup) {m : ℕ}
    (cut : Fin m → PSLAxis Gamma) (c : Vertex Gamma cut) (z : CutPoint Gamma cut)
    (hzc : ConnectedComponents.mk z = c) :
    componentRegion Gamma cut c = connectedComponentIn (cutOpen Gamma cut) z.val := by
  rw [connectedComponentIn_eq_image z.property]
  ext x
  constructor
  · rintro ⟨hx,hxc⟩
    exact ⟨⟨x,hx⟩, ConnectedComponents.coe_eq_coe'.mp (hxc.trans hzc.symm),rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,(ConnectedComponents.coe_eq_coe'.mpr hy).trans hzc⟩

theorem componentRegion_preconnected (Gamma : SurfaceGroup) {m : ℕ}
    (cut : Fin m → PSLAxis Gamma) (c : Vertex Gamma cut) :
    IsPreconnected (componentRegion Gamma cut c) := by
  obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe c
  rw [componentRegion_eq_componentIn Gamma cut c z hz]
  exact isPreconnected_connectedComponentIn

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

/-- A genuine filled interior cannot cut through any full-cut component:
its actual frontier is in the cut, so intersection forces full containment. -/
theorem component_meeting_support_subset
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D)
    (hmeet : (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ∩
      liftedInterior B hc h W D P s).Nonempty) :
    componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ⊆
      liftedInterior B hc h W D P s := by
  apply (componentRegion_preconnected _ _ c).subset_of_closure_inter_subset
    (liftedInterior_open B hc h W D P s) hmeet
  rintro z ⟨hzcl,hzR⟩
  by_contra hzU
  have hfront : z ∈ frontier (liftedInterior B hc h W D P s) := by
    rw [frontier,(liftedInterior_open B hc h W D P s).interior_eq]
    exact ⟨hzcl,hzU⟩
  exact hzR.1 (liftedInterior_frontier_subset_cut B hc h W D P s hfront)

/-- The actual upstairs cut component equals the maximal component in the
literal preimage of ONE genuine filled interior, at an actual meeting point. -/
theorem component_meeting_support_eq
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D)
    (hmeet : (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ∩
      liftedInterior B hc h W D P s).Nonempty) :
    ∃ z : ℍ, z ∈ componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ∧
      z ∈ liftedInterior B hc h W D P s ∧
      componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c =
        connectedComponentIn (liftedInterior B hc h W D P s) z := by
  obtain ⟨z,hzR,hzU⟩ := hmeet
  have hRsub := component_meeting_support_subset B hc h W D P c s ⟨z,hzR,hzU⟩
  refine ⟨z,hzR,hzU,Subset.antisymm ?_ ?_⟩
  · exact (componentRegion_preconnected _ _ c).subset_connectedComponentIn hzR hRsub
  · have hsub : connectedComponentIn (liftedInterior B hc h W D P s) z ⊆
        connectedComponentIn (cutOpen (sourceGroup B.surface h) (fullCutAxes B hc h W D P)) z :=
      connectedComponentIn_mono z (liftedInterior_subset_cutOpen B hc h W D P s)
    rw [← componentRegion_eq_componentIn _ _ c ⟨z,hzR.1⟩ hzR.2] at hsub
    exact hsub

end WP.V5.Local.FilledComponent
