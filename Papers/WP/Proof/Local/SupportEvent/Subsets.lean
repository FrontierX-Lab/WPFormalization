import Papers.WP.Proof.Local.SupportEvent.Event

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.SupportEvent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEquivalence WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Original ambient primitive tuple event for one physical support image,
with no arbitrary carrier assignment or intrinsic-fullness definition. -/
def ambientPhysicalTupleSubset (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) (j : ℕ) : Set (PrimitiveDeckTuple (sourceGroup B.surface h) j) :=
  {a | physicalWordSupport B hc h SP Y (fun i => (a.val i : PSL2))}

theorem ambientPhysicalTupleSubset_invariant (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) (j : ℕ) :
    ConjugationInvariant (sourceGroup B.surface h) j (ambientPhysicalTupleSubset B hc h SP Y j) := by
  intro g a
  change physicalWordSupport B hc h SP Y (fun i => (g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹) ↔ _
  exact physicalWordSupport_conjugate_iff B hc h SP Y _ g

/-- Direct original-geometry proof of local physical support invariance.
No native core/fullness equivalence or external classical theorem is used. -/
theorem local_support_conjugation_invariant (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) (j : ℕ) :
    ConjugationInvariant (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) j
      (ambientSupportSubset B hc h W D SP s j) := by
  intro g a
  let gB : Deck (sourceGroup B.surface h) := ⟨(g : PSL2),
    subgroupPSL_le (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) g.property⟩
  change physicalWordSupport B hc h SP (WP.V5.Local.FilledComponent.filledInterior B hc h W D SP s)
    (fun i => (g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹) ↔ _
  exact physicalWordSupport_conjugate_iff B hc h SP _ _ gB

theorem measurable_ambientPhysical_observable (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (quotientTupleSum (sourceGroup B.surface h) R j (ambientPhysicalTupleSubset B hc h SP Y j)
      (ambientPhysicalTupleSubset_invariant B hc h SP Y j) f) :=
  measurable_quotientTupleSum _ R j _ (ambientPhysicalTupleSubset_invariant B hc h SP Y j) f hf

end WP.V5.Local.SupportEvent
