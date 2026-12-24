import Papers.WP.Proof.Local.SupportEquivalence.Reverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.SupportEquivalence
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.External.ShortFillingGeometry
open WP.V5.Local.HullComponents WP.V5.Local.GraphOrbits WP.V5.Local.SelectedSupport
open WP.V5.Local.TupleAnnular WP.V5.Local.NativeWordHull WP.V5.Local.NativeCoreEmbedding WP.V5.Local.SupportConjugation
open WP.V5.Local.FilledComponent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
  (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
  (hs : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
  (hd : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d))




/-- COMPLETE pointwise same-source geometric equivalence, all arities.
Existence of the actual matching nonannular cluster remains in the conclusion;
no tuple-support or desired equality is an extra hypothesis/field. -/
theorem native_full_iff_ambient_cluster {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) :
    wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a ↔
      ∃ t : SupportCluster B hc h (shortBasedWords a) E,
        filledInterior B hc h (shortBasedWords a) E SP t=filledInterior B hc h W D SP s := by
  constructor
  · exact native_full_selects_ambient_cluster B hc h W D SP l s hz hs hd a ha E
  · rintro ⟨t,ht⟩
    exact ambient_cluster_support_implies_native_full B hc h W D SP l s hz hs hd a ha E t ht

/-- Fullness is equivalent to membership in the ORIGINAL actual support-
image family of the original physical finite word catalogue. -/
theorem native_full_iff_ambient_filledImages {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) :
    wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a ↔
      filledInterior B hc h W D SP s ∈ filledImages B hc SP (catalog B hc h (shortBasedWords a) E) := by
  rw [native_full_iff_ambient_cluster B hc h W D SP l s hz hs hd a ha E,filledImages_word_catalog]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,ht.symm⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,ht.symm⟩

/-- The matching actual cluster is also UNIQUE; uniqueness is proved from
physical disjointness, not assumed in the indexing or support definition. -/
theorem native_full_iff_unique_ambient_cluster {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) :
    wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a ↔
      ∃! t : SupportCluster B hc h (shortBasedWords a) E,
        filledInterior B hc h (shortBasedWords a) E SP t=filledInterior B hc h W D SP s := by
  constructor
  · exact native_full_selects_unique_ambient_cluster B hc h W D SP l s hz hs hd a ha E
  · intro hUnique
    obtain ⟨t,ht⟩ := hUnique.exists
    exact ambient_cluster_support_implies_native_full B hc h W D SP l s hz hs hd a ha E t ht

end WP.V5.Local.SupportEquivalence
