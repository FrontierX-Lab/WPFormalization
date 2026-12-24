import Papers.WP.Proof.Local.FilledComponent.BasedCarrier
import Papers.WP.Proof.Local.CoreCover.CoreHull

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CollisionCarrier
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.ClusterBoundaries WP.V5.Local.WordClusters WP.V5.Local.FilledComponent WP.V5.Local.CutTree
open WP.V5.Local.FullWordCut WP.V5.Local.TupleAnnular WP.V5.Local.CoreCover
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

/-- A subgroup ACTUALLY carried by one component has its literal Nielsen
core inside that component's closed convex lift. The interior therefore
lies in the original physical filled interior. Only subgroup containment
is used; no equality with graph monodromy or word-hull filling is inferred. -/
theorem carried_core_in_filled_interior
    (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (W:Finset PSL2) (D:WordRootFamily (sourceGroup B.surface h) W)
    (P:SupportingPieceClassics B hc) (s:SupportCluster B hc h W D)
    (z:ℍ) (hz:z∈liftedInterior B hc h W D P s) (H:Subgroup PSL2)
    (hH:H≤(liftedSupportStabilizer B hc h W D P s z).map
      (sourceGroup B.surface h).val.group.subtype) :
    interior (coreDomain H)⊆liftedInterior B hc h W D P s := by
  have hzCut:=liftedInterior_subset_cutOpen B hc h W D P s hz
  let c:Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P):=
    ConnectedComponents.mk ⟨z,hzCut⟩
  have hzR:z∈componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c:=⟨hzCut,rfl⟩
  obtain ⟨y,_hyR,_hyU,he⟩:=component_meeting_support_eq B hc h W D P c s ⟨z,hzR,hz⟩
  have he':componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c=
      connectedComponentIn (liftedInterior B hc h W D P s) z := by
    rw [he]
    exact connectedComponentIn_eq (he ▸ hzR)
  have hstab:=componentStabilizer_eq_liftedSupportStabilizer B hc h W D P c s z he'
  have hle:H≤(componentStabilizer (sourceGroup B.surface h)
      (fullCutAxes B hc h W D P) c).map (sourceGroup B.surface h).val.group.subtype:=by
    rw [hstab];exact hH
  have hs:=WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P
  have hgeo:=WP.V5.Local.Complement.Classical.cut_component_geometry _ _ hs c
  have hcore:coreDomain H⊆componentClosure (sourceGroup B.surface h)
      (fullCutAxes B hc h W D P) c := by
    apply coreDomain_subset_invariant_convex H _ isClosed_closure hgeo.1
      (componentClosure_nonempty _ _ c)
    intro g x hx
    obtain ⟨d,hd,hde⟩:=Subgroup.mem_map.mp (hle g.property)
    rw [←hde]
    exact componentClosure_invariant _ _ c d hd x hx
  have hi:=interior_mono hcore
  rw [hgeo.2] at hi
  exact hi.trans (component_meeting_support_subset B hc h W D P c s ⟨z,hzR,hz⟩)

/-- Every genuinely noncyclic original tuple gives ONE actual supporting
cluster containing the interiors of ALL subcores of its generated group.
The same original word graph, root choices, support and lift are retained. -/
theorem noncyclic_tuple_carries_all_subcores
    (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (P:SupportingPieceClassics B hc) {j:ℕ} (a:Fin j→PSL2)
    (ha:∀i,a i∈(sourceGroup B.surface h).val.group)
    (D:WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (hn:¬IsCyclic (tupleGeneratedGroup a)) :
    ∃(s:SupportCluster B hc h (shortBasedWords a) D) (z:ℍ),
      z∈liftedInterior B hc h (shortBasedWords a) D P s ∧
      tupleGeneratedGroup a≤(liftedSupportStabilizer B hc h (shortBasedWords a) D P s z).map
        (sourceGroup B.surface h).val.group.subtype ∧
      ∀H:Subgroup PSL2,H≤tupleGeneratedGroup a→
        interior (coreDomain H)⊆liftedInterior B hc h (shortBasedWords a) D P s := by
  obtain ⟨s,z,hz,hle⟩:=noncyclic_tuple_has_actual_filled_carrier B hc h P a ha D hn
  refine ⟨s,z,hz,hle,?_⟩
  intro H hH
  exact carried_core_in_filled_interior B hc h _ D P s z hz H (hH.trans hle)

end WP.V5.Stage1.CollisionCarrier
