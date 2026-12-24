import Papers.WP.Proof.Local.WordLines.FullBorel
import Papers.WP.Proof.Local.SupportConjugation.FullSupport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- EXACT original partial-core word graph upstairs. Actual fiber identities
are used only inside the true source domain; its arbitrary outside-domain
project totalization is never queried. -/
theorem source_upstairs_wordGraph_eq (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i ∈ sourceDeck S) :
    SupportConjugation.upstairsGraph S (SupportConjugation.wordGraph S a) =
      WordMinimum.wordGraph (sourceGroup S h) (shortBasedWords a) := by
  have hdom (w : axialWords (shortBasedWords a)) : axisSet w.val ⊆ S.domain := by
    rw [hCore]
    exact CoreCover.axisSet_subset_core (sourceDeck S) w.val
      (shortBasedWords_mem_group a _ ha w.val (Finset.mem_filter.mp w.property).1)
      (Finset.mem_filter.mp w.property).2
  ext z
  constructor
  · rintro ⟨hz,hzG⟩
    obtain ⟨w,y,hy,he⟩ := mem_iUnion.mp hzG
    obtain ⟨d,hd⟩ := (S.fibers y (hdom w hy) z hz).mp he
    let g := (sourceDeckEquiv S).symm d
    have hact : d.val y=(g : PSL2) • y := by
      simpa only [g,MulEquiv.apply_symm_apply] using sourceDeckEquiv_action S g y
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨g,y,hy,hact.symm.trans hd⟩⟩
  · intro hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    obtain ⟨g,y,hy,he⟩ := mem_iUnion.mp hw
    change (g : PSL2) • y=z at he
    have hyD := S.invariant (sourceDeckEquiv S g) y (hdom w hy)
    have hzD' : (g : PSL2) • y ∈ S.domain := (sourceDeckEquiv_action S g y) ▸ hyD
    have hzD : z ∈ S.domain := he ▸ hzD'
    refine ⟨hzD,mem_iUnion.mpr ⟨w,y,hy,?_⟩⟩
    exact (SupportConjugation.source_project_deck S h g y (hdom w hy)).symm.trans
      (congrArg S.project he)

/-- The ORIGINAL actual graph-hull predicate is the same literal PSL core
component predicate, for any genuine partial-core quotient presentation.
No separate source model or arbitrary support assignment is introduced. -/
theorem source_wordHullFillsDomain_iff_componentCoreFull
    (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i ∈ sourceDeck S) :
    SupportConjugation.wordHullFillsDomain S a ↔
      componentCoreFull (sourceGroup S h) (shortBasedWords a) := by
  let G := SupportConjugation.upstairsGraph S (SupportConjugation.wordGraph S a)
  have hG : G=WordMinimum.wordGraph (sourceGroup S h) (shortBasedWords a) :=
    source_upstairs_wordGraph_eq S h hCore a ha
  have hfiber (c : ConnectedComponents G) (x : G) (hxc : ConnectedComponents.mk x=c) :
      SupportConjugation.liftedGraphComponent S (SupportConjugation.wordGraph S a) c =
        connectedComponentIn G x.val := by
    rw [connectedComponentIn_eq_image x.property]
    ext z
    constructor
    · rintro ⟨hz,hzC⟩
      exact ⟨⟨z,hz⟩,ConnectedComponents.coe_eq_coe'.mp (hzC.trans hxc.symm),rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.property,(ConnectedComponents.coe_eq_coe'.mpr hq).trans hxc⟩
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨x,hxc⟩ := ConnectedComponents.surjective_coe c
    refine ⟨x.val,hG ▸ x.property,?_⟩
    rw [hfiber c x hxc] at hc
    have he := congrArg (fun Z : Set ℍ => closedGeodesicHull (connectedComponentIn Z x.val)) hG
    exact (he.symm.trans hc).trans hCore
  · rintro ⟨x,hx,hFull⟩
    let q : G := ⟨x,hG.symm ▸ hx⟩
    refine ⟨ConnectedComponents.mk q,?_⟩
    rw [hfiber _ q rfl]
    change closedGeodesicHull (connectedComponentIn G x)=S.domain
    have he := congrArg (fun Z : Set ℍ => closedGeodesicHull (connectedComponentIn Z x)) hG
    exact he.trans (hFull.trans hCore.symm)

end WP.V5.Local.WordLines
