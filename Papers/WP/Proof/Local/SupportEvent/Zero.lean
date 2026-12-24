import Papers.WP.Proof.Local.SupportEvent.Subsets
import Papers.WP.Proof.Local.SupportConjugation.Zero
import Papers.WP.Proof.Local.CarrierWords.Catalog

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.SupportEvent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.CarrierWords WP.V5.Local.ClusterBoundaries
open WP.V5.Local.SupportConjugation WP.V5.Local.SupportCosets WP.V5.Local.SupportEquivalence
open WP.V5.Local.FixedTuple
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The actual empty word graph has no nonannular support cluster. This is
pure original geometry, independent of any native-core realization. -/
theorem physicalWordSupport_order_zero (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) (a : Fin 0 → PSL2) : ¬physicalWordSupport B hc h SP Y a := by
  rintro ⟨E,hE⟩
  rw [filledImages_word_catalog] at hE
  obtain ⟨s,_hs⟩ := hE
  obtain ⟨gamma,hg⟩ := clusterCurves_nonempty B hc h (WP.V5.Local.TupleAnnular.shortBasedWords a) E s.val
  have hgCat := cluster_class_mem_catalog B hc h _ E s.val gamma hg
  have hp : B.surface.project ((B.curves.representative gamma).axis 0) ∈
      carrier B (catalog B hc h (WP.V5.Local.TupleAnnular.shortBasedWords a) E) :=
    mem_iUnion₂.mpr ⟨gamma,hgCat,_,mem_range_self 0,rfl⟩
  have hTr : carrier B (catalog B hc h (WP.V5.Local.TupleAnnular.shortBasedWords a) E)=
      wordGraph B.surface a := closedWordCatalog_trace B.surface hc h B.curves _ E
  rw [hTr,wordGraph_order_zero] at hp
  exact hp

theorem ambientPhysicalTupleSubset_order_zero (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) : ambientPhysicalTupleSubset B hc h SP Y 0=∅ := by
  ext a
  simp only [ambientPhysicalTupleSubset,mem_ofPred_eq,mem_empty_iff_false,iff_false]
  exact physicalWordSupport_order_zero B hc h SP Y _

/-- Pure physical-support zero statement; no intrinsic/fullness geometric
comparison or added native witness is required. Original factorial0 mass is
still the independent unit term, and is NOT set to zero. -/
theorem local_support_subset_order_zero (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) : ambientSupportSubset B hc h W D SP s 0=∅ := by
  ext a
  change physicalWordSupport B hc h SP (WP.V5.Local.FilledComponent.filledInterior B hc h W D SP s)
    (fun i => (a.val i : PSL2)) ↔ False
  exact iff_false_intro (physicalWordSupport_order_zero B hc h SP _ _)

end WP.V5.Local.SupportEvent
