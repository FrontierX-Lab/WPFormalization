import Papers.WP.Proof.Local.SelectedSupport.Forward
import Papers.WP.Proof.Local.SupportConjugation.Family

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.SelectedSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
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




/-- The actual nonannular word-cluster index matching the fixed support
is UNIQUE. Disjoint physical support images and their proved nonemptiness
supply uniqueness, not an indexing/interface premise. -/
theorem native_full_selects_unique_ambient_cluster {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (hFull : wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a) :
    ∃! t : SupportCluster B hc h (shortBasedWords a) E,
      filledInterior B hc h (shortBasedWords a) E SP t=filledInterior B hc h W D SP s := by
  obtain ⟨t,ht⟩ := native_full_selects_ambient_cluster B hc h W D SP l s hz hs hd a ha E hFull
  refine ⟨t,ht,?_⟩
  intro u hu
  apply Subtype.ext
  by_contra hne
  have hd := WP.V5.Local.ClusterHulls.cluster_support_interiors_disjoint B hc h (shortBasedWords a) E SP
    u.val t.val u.property t.property hne
  change Disjoint (filledInterior B hc h (shortBasedWords a) E SP u)
    (filledInterior B hc h (shortBasedWords a) E SP t) at hd
  rw [hu,ht] at hd
  obtain ⟨p,hp⟩ := filledInterior_nonempty B hc h W D SP s
  exact Set.disjoint_left.mp hd hp hp

/-- Membership in the ORIGINAL actual finite-catalogue support-image family
is a proved consequence of intrinsic core fullness; no arbitrary carrier
index or desired tuple-support assignment enters the statement. -/
theorem native_full_mem_ambient_filledImages {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (hFull : wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a) :
    filledInterior B hc h W D SP s ∈ filledImages B hc SP (catalog B hc h (shortBasedWords a) E) := by
  rw [filledImages_word_catalog]
  obtain ⟨t,ht⟩ := native_full_selects_ambient_cluster B hc h W D SP l s hz hs hd a ha E hFull
  exact ⟨t,ht.symm⟩

end WP.V5.Local.SelectedSupport
