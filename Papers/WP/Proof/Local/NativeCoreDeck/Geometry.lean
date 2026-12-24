import Papers.WP.Proof.Local.NativeCoreDeck.Reference

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeCoreDeck
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.SupportCut
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Local.CoreSL

/-- Existence of the exact native source with all its geometry witnesses
DERIVED. No unconstructed source, arbitrary kappa or desired carrier identity
is supplied as an extra field. This is pointwise and not a joint FN family. -/
theorem exists_reference_native_source
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D) :
    ∃ (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
      (hs : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l,
          InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
            (Ico 0 (Classes.length l.group c)))
      (hd : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
          Disjoint (Classes.trace l.group c) (Classes.trace l.group d)),
      sourceDeck (referenceNativeSurface B hc h W D SP l s hz hs hd)=
        subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) ∧
      DeckRegularity (referenceNativeSurface B hc h W D SP l s hz hs hd) ∧
      (referenceNativeSurface B hc h W D SP l s hz hs hd).domain=
        CoreCover.coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  have hz0 := liftedInterior_subset_cutOpen B hc h W D SP s (referencePoint_mem B hc h W D SP s)
  have hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l) := by
    rwa [fullCutOpen_eq]
  exact ⟨hz,fullCutSL_simple B hc h W D SP l,fullCutSL_disjoint B hc h W D SP l,
    reference_native_sourceDeck B hc h W D SP l s hz _ _,
    reference_native_regularity B hc h W D SP l s hz _ _,
    reference_native_domain B hc h W D SP l s hz _ _⟩

end WP.V5.Local.NativeCoreDeck
