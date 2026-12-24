import Papers.WP.Proof.Local.PhysicalReindex.ReferenceImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets
open WP.V5.Local.GraphOrbits WP.V5.Local.ClusterHulls
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

/-- Two literal reference lifts of the SAME physical image are genuine
actual deck translates. No matching of individual closed conjugacy classes
is substituted for this common component statement. -/
theorem same_support_reference_translate (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W V : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (E : WordRootFamily (sourceGroup B.surface h) V) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
    (t : SupportCluster B hc h V E)
    (hSame : filledInterior B hc h V E SP t=filledInterior B hc h W D SP s) :
    ∃ g : Deck (sourceGroup B.surface h),
      g • referenceLift B hc h W D SP s=referenceLift B hc h V E SP t := by
  let y := referencePoint B hc h V E SP t
  have hy : B.surface.project y ∈ filledInterior B hc h W D SP s := by
    rw [←hSame]
    exact referencePoint_mem B hc h V E SP t
  rw [←reference_projection_surjective B hc h W D SP l s] at hy
  obtain ⟨x,hx,hxy⟩ := hy
  obtain ⟨a,ha⟩ := (B.surface.fibers x (hc ▸ mem_univ x) y (hc ▸ mem_univ y)).mp hxy
  let g : Deck (sourceGroup B.surface h) := (sourceDeckEquiv B.surface).symm a
  have hg (z : ℍ) : (g : PSL2) • z=a.val z := by
    exact (sourceDeckEquiv_action B.surface g z).symm.trans (congrArg (fun b : B.surface.Γ => b.val z)
      ((sourceDeckEquiv B.surface).apply_symm_apply a))
  let Z := liftedInterior B hc h W D SP s
  have hZ : a.val '' Z=Z := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change B.surface.project (a.val w) ∈ filledInterior B hc h W D SP s
      rwa [project_deck B hc a]
    · intro hz
      refine ⟨a.val.symm z,?_,a.val.apply_symm_apply z⟩
      change B.surface.project (a.val.symm z) ∈ filledInterior B hc h W D SP s
      have he := project_deck B hc a⁻¹ z
      change B.surface.project (a.val.symm z)=B.surface.project z at he
      rwa [he]
  have hxZ : x ∈ Z := connectedComponentIn_subset Z (referencePoint B hc h W D SP s) hx
  have hxC : connectedComponentIn Z x=referenceLift B hc h W D SP s :=
    (connectedComponentIn_eq hx).symm
  have hY : liftedInterior B hc h V E SP t=Z := by
    change B.surface.project ⁻¹' filledInterior B hc h V E SP t=Z
    rw [hSame]
    rfl
  refine ⟨g,?_⟩
  have he := a.val.toHomeomorph.image_connectedComponentIn hxZ
  change a.val '' connectedComponentIn Z x=connectedComponentIn (a.val '' Z) (a.val x) at he
  rw [hZ,ha,hxC] at he
  change g • referenceLift B hc h W D SP s=connectedComponentIn (liftedInterior B hc h V E SP t) y
  rw [hY,←he]
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,(hg w).symm⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,hg w⟩

end WP.V5.Local.PhysicalReindex
