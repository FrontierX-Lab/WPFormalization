import Papers.WP.Proof.Local.SupportEquivalence.Equivalence
import Papers.WP.Proof.Local.SupportConjugation.Zero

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

/-- Literal ORIGINAL physical-support predicate on actual Href primitive
tuples. Its definition uses only ordinary source word roots and the actual
original finite-catalogue support-image family, independently of native hull
fullness, convergence, counting identities or any interface assignment. -/
def ambientSupportSubset (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) (j : ℕ) :
    Set (WP.V5.Local.FixedTuple.PrimitiveDeckTuple
      (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) j) :=
  {q | ∃ E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i => (q.val i : PSL2))),
    filledInterior B hc h W D SP s ∈ filledImages B hc SP
      (catalog B hc h (shortBasedWords (fun i => (q.val i : PSL2))) E)}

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




/-- Complete geometric identification, proved using the two directions of
the actual support equivalence. Ordinary root-family existence is obtained
inside the proof; no admitted selector appears in the definition above. -/
theorem ambientSupportSubset_eq_relativeCoreSubset (j : ℕ) :
    ambientSupportSubset B hc h W D SP s j=
      relativeCoreSubset (referenceNativeSurface B hc h W D SP l s hz hs hd)
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) j := by
  ext q
  have ha : ∀ i, (q.val i : PSL2) ∈ subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h W D SP s) := fun i => (q.val i).property
  change (∃ E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i => (q.val i : PSL2))),
    filledInterior B hc h W D SP s ∈ filledImages B hc SP
      (catalog B hc h (shortBasedWords (fun i => (q.val i : PSL2))) E)) ↔
    wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) (fun i => (q.val i : PSL2))
  constructor
  · rintro ⟨E,hE⟩
    exact (native_full_iff_ambient_filledImages B hc h W D SP l s hz hs hd _ ha E).mpr hE
  · intro hFull
    have haG : ∀ i, (q.val i : PSL2) ∈ sourceDeck B.surface := fun i =>
      subgroupPSL_le (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) (ha i)
    obtain ⟨E⟩ := exists_wordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i => (q.val i : PSL2)))
      (fun w hw => shortBasedWords_mem_group _ _ haG w hw)
    exact ⟨E,(native_full_iff_ambient_filledImages B hc h W D SP l s hz hs hd _ ha E).mp hFull⟩

include l hz hs hd

/-- Invariance of the ORIGINAL support predicate is a derived theorem on
the same actual subgroup, not an observable/law interface field. -/
theorem ambientSupportSubset_invariant (j : ℕ) :
    WP.V5.Local.FixedTuple.ConjugationInvariant
      (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) j
      (ambientSupportSubset B hc h W D SP s j) := by
  rw [ambientSupportSubset_eq_relativeCoreSubset B hc h W D SP l s hz hs hd j]
  exact relativeCoreSubset_invariant _
    (reference_native_regularity B hc h W D SP l s hz hs hd)
    (reference_native_is_core B hc h W D SP l s hz hs hd)
    (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (reference_native_sourceDeck B hc h W D SP l s hz hs hd) j

/-- Nonannular physical support has no order-zero tuple. This does not
change the ORIGINAL independent factorial0/prelimit mass, which is one. -/
theorem ambientSupportSubset_order_zero : ambientSupportSubset B hc h W D SP s 0=∅ := by
  rw [ambientSupportSubset_eq_relativeCoreSubset B hc h W D SP l s hz hs hd 0]
  ext q
  simp only [relativeCoreSubset,mem_ofPred_eq,mem_empty_iff_false,iff_false]
  exact wordHullFillsDomain_order_zero _ _

end WP.V5.Local.SupportEquivalence
