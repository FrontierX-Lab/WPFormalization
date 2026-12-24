import Papers.WP.Proof.Local.NativeWordHull.AmbientComponents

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




/-- A full-support tuple on the actual intrinsic core produces an ACTUAL
original upstairs word-graph component whose projected hull interior is
exactly the independently fixed ambient support. This is a geometric
consequence, not a new support assignment or a per-class MI assertion. -/
theorem reference_word_hull_ambient_image {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (hFull : wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a) :
    ∃ p ∈ interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
        B.surface.project ⁻¹' wordGraph B.surface a,
      B.surface.project '' interior (closedGeodesicHull
        (connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) p))=
          filledInterior B hc h W D SP s := by
  obtain ⟨p,hp,hHull⟩ := (reference_word_hull_iff_ambient_component B hc h W D SP l s hz hs hd a ha).mp hFull
  refine ⟨p,hp,?_⟩
  rw [hHull]
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  change B.surface.project '' interior (FiniteCut.pieceDomain l.group
    (fullCutSL B hc h W D SP l) (referencePoint B hc h W D SP s))=_
  rw [FiniteCut.pieceDomain_interior_eq_component l.group (fullCutSL B hc h W D SP l)
    (referencePoint B hc h W D SP s) hz,reference_component_eq]
  exact referenceLift_project_image B hc h W D SP
    (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift (sourceGroup B.surface h) l) s

end WP.V5.Local.NativeWordHull
