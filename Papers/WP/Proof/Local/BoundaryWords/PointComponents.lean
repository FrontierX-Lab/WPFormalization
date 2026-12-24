import Papers.WP.Proof.Local.SupportConjugation.FullSupport

noncomputable section
set_option autoImplicit false
universe u
open Set
namespace WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation

lemma liftedGraphComponent_eq_componentIn (S : QuotientSurface.{u}) (G : Set S.Point)
    (x : upstairsGraph S G) :
    liftedGraphComponent S G (ConnectedComponents.mk x)=connectedComponentIn (upstairsGraph S G) x.val := by
  rw [connectedComponentIn_eq_image x.property]
  ext z
  constructor
  · rintro ⟨hz,he⟩
    exact ⟨⟨z,hz⟩,ConnectedComponents.coe_eq_coe'.mp he,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.property,ConnectedComponents.coe_eq_coe'.mpr hq⟩

/-- Pure exact reindexing of the ACTUAL component-hull predicate by a real
upstairs graph point. No selected component or reconstruction is a field. -/
theorem graphHullFillsDomain_iff_point (S : QuotientSurface.{u}) (G : Set S.Point) :
    graphHullFillsDomain S G ↔ ∃ p ∈ upstairsGraph S G,
      closedGeodesicHull (connectedComponentIn (upstairsGraph S G) p)=S.domain := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective c
    exact ⟨x.val,x.property,by rwa [←liftedGraphComponent_eq_componentIn S G x]⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨ConnectedComponents.mk ⟨p,hp⟩,by rwa [liftedGraphComponent_eq_componentIn S G ⟨p,hp⟩]⟩

end WP.V5.Local.BoundaryWords
