import Papers.WP.Proof.Local.CarrierPartition.Roots
import Papers.WP.Proof.Local.SupportConjugation.Countable
import Papers.WP.Proof.Local.SupportEvent.Zero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.CarrierPartition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation WP.V5.Local.WordClusters
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Existential ordinary root data can be replaced by ANY given ordinary
root family, because the actual primitive catalogue is proved independent. -/
theorem physicalWordSupport_iff_given_roots (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) (Y : Set B.surface.Point) {j : ℕ}
    (a : Fin j → PSL2) (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) :
    physicalWordSupport B hc h SP Y a ↔ Y ∈ filledImages B hc SP (catalog B hc h (shortBasedWords a) E) := by
  constructor
  · rintro ⟨D,hD⟩
    have he := closedWordCatalog_root_independent B.surface hc h B.curves (shortBasedWords a) D E
    change Y ∈ filledImages B hc SP (closedWordCatalog B.surface hc h B.curves (shortBasedWords a) E)
    change Y ∈ filledImages B hc SP (closedWordCatalog B.surface hc h B.curves (shortBasedWords a) D) at hD
    rwa [he] at hD
  · intro hE
    exact ⟨E,hE⟩

theorem physicalWordSupport_mem_allFilledImages (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) (Y : Set B.surface.Point) {j : ℕ} (a : Fin j → PSL2)
    (ha : physicalWordSupport B hc h SP Y a) : Y ∈ allFilledImages B hc SP := by
  obtain ⟨E,hE⟩ := ha
  exact ⟨catalog B hc h (shortBasedWords a) E,hE⟩

end WP.V5.Local.CarrierPartition
