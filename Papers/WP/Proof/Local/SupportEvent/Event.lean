import Papers.WP.Proof.Local.SupportEquivalence.Subset

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.SupportEvent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.SupportConjugation WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Physical ORIGINAL word-support event, independent of subgroup/fullness
or a chosen root-family selector. All quantities are the original actual
finite word catalogue and actual nonannular support-image family. -/
def physicalWordSupport (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) {j : ℕ} (a : Fin j → PSL2) : Prop :=
  ∃ E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a),
    Y ∈ filledImages B hc SP (catalog B hc h (shortBasedWords a) E)

/-- ONE simultaneous actual ambient deck conjugation preserves the physical
support event. This uses the proved original primitive-class catalogue
identity, rather than a desired support-assignment/invariance field. -/
theorem physicalWordSupport_conjugate_forward (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) {j : ℕ} (a : Fin j → PSL2) (g : Deck (sourceGroup B.surface h))
    (ha : physicalWordSupport B hc h SP Y a) :
    physicalWordSupport B hc h SP Y (fun i => (g : PSL2)*a i*(g : PSL2)⁻¹) := by
  obtain ⟨E,hE⟩ := ha
  unfold physicalWordSupport
  rw [←conjugate_shortBasedWords]
  refine ⟨conjugateFamily (sourceGroup B.surface h) g (shortBasedWords a) E,?_⟩
  change Y ∈ filledImages B hc SP (closedWordCatalog B.surface hc h B.curves
    (conjugateWords (g : PSL2) (shortBasedWords a))
    (conjugateFamily (sourceGroup B.surface h) g (shortBasedWords a) E))
  rw [closedWordCatalog_conjugate]
  exact hE

theorem physicalWordSupport_conjugate_iff (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) {j : ℕ} (a : Fin j → PSL2) (g : Deck (sourceGroup B.surface h)) :
    physicalWordSupport B hc h SP Y (fun i => (g : PSL2)*a i*(g : PSL2)⁻¹) ↔
      physicalWordSupport B hc h SP Y a := by
  constructor
  · intro ha
    have hb := physicalWordSupport_conjugate_forward B hc h SP Y
      (fun i => (g : PSL2)*a i*(g : PSL2)⁻¹) g⁻¹ ha
    have he : (fun i => (g : PSL2)⁻¹*((g : PSL2)*a i*(g : PSL2)⁻¹)*(g : PSL2))=a := by
      funext i
      group
    simpa only [Subgroup.coe_inv,inv_inv,he] using hb
  · exact physicalWordSupport_conjugate_forward B hc h SP Y a g

end WP.V5.Local.SupportEvent
