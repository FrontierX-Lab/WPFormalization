import Papers.WP.Proof.Local.NativeWordHull.SupportClopen
import Papers.WP.Proof.Local.NativeWordHull.ClopenComponents

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeWordHull
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.NativeCoreEmbedding WP.V5.Local.SupportConjugation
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




/-- The WHOLE original upstairs word-graph component at a real reference
core interior point equals its restriction to that core interior. Actual
clopen support descent and maximal connected components prove the common
lift; no individual-conjugacy-to-common-coset inference is used. -/
theorem reference_word_component_eq {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (p : ℍ) (hpI : p ∈ interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain)
    (hpG : p ∈ B.surface.project ⁻¹' wordGraph B.surface a) :
    connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) p=
      connectedComponentIn (interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
        B.surface.project ⁻¹' wordGraph B.surface a) p := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let G := B.surface.project ⁻¹' wordGraph B.surface a
  let f : G → wordGraph B.surface a := fun z => ⟨B.surface.project z.val,z.property⟩
  have hf : Continuous f := ((CoreCover.source_projection_continuous B.surface hc).comp
    continuous_subtype_val).subtype_mk _
  have hClopen : IsClopen {z : G | z.val ∈ liftedInterior B hc h W D SP s} :=
    (reference_support_clopen_in_wordGraph B hc h W D SP l s hz hs hd a ha).preimage hf
  have hInt : interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain=
      connectedComponentIn (liftedInterior B hc h W D SP s) (referencePoint B hc h W D SP s) := by
    change interior (FiniteCut.pieceDomain l.group (fullCutSL B hc h W D SP l)
      (referencePoint B hc h W D SP s))=referenceLift B hc h W D SP s
    rw [FiniteCut.pieceDomain_interior_eq_component l.group (fullCutSL B hc h W D SP l)
      (referencePoint B hc h W D SP s) hz,reference_component_eq]
  have he := graph_component_eq_inter_component G (liftedInterior B hc h W D SP s) hClopen
    (referencePoint B hc h W D SP s) p hpG (hInt.subset hpI)
  rwa [←hInt] at he

/-- Exact native full-core word-hull locus in terms of a WHOLE actual
original-source word-graph component, at a true reference interior point.
The component is not replaced by a chosen orbit/coset or a free decoder. -/
theorem reference_word_hull_iff_ambient_component {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) :
    wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a ↔
      ∃ p ∈ interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
          B.surface.project ⁻¹' wordGraph B.surface a,
        closedGeodesicHull (connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) p)=
          (referenceNativeSurface B hc h W D SP l s hz hs hd).domain := by
  rw [reference_word_hull_iff_ambient_interior B hc h W D SP l s hz hs hd a ha]
  constructor
  · rintro ⟨p,hp,hHull⟩
    exact ⟨p,hp,by rwa [reference_word_component_eq B hc h W D SP l s hz hs hd a ha p hp.1 hp.2]⟩
  · rintro ⟨p,hp,hHull⟩
    exact ⟨p,hp,by rwa [←reference_word_component_eq B hc h W D SP l s hz hs hd a ha p hp.1 hp.2]⟩

end WP.V5.Local.NativeWordHull
