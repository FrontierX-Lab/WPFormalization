import Papers.WP.Proof.Local.NativeCoreEmbedding.ReferenceGraph
import Papers.WP.Proof.Local.NativeCoreEmbedding.Preimage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeCoreEmbedding
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.SupportConjugation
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




/-- Exact equality of the actual upstairs word graphs ON THE REAL CORE
INTERIOR. Boundary self-pair germs are not collapsed or silently discarded
from a claimed whole closed-core identity. -/
theorem reference_upstairs_wordGraph_interior {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) :
    interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
        (referenceNativeSurface B hc h W D SP l s hz hs hd).project ⁻¹'
          wordGraph (referenceNativeSurface B hc h W D SP l s hz hs hd) a=
      interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
        B.surface.project ⁻¹' wordGraph B.surface a := by
  ext z
  constructor
  · rintro ⟨hzI,hzG⟩
    change (referenceNativeSurface B hc h W D SP l s hz hs hd).project z ∈
      wordGraph (referenceNativeSurface B hc h W D SP l s hz hs hd) a at hzG
    have hm : coreToAmbient B hc h W D SP l s hz hs hd
        ((referenceNativeSurface B hc h W D SP l s hz hs hd).project z) ∈
        coreToAmbient B hc h W D SP l s hz hs hd ''
          wordGraph (referenceNativeSurface B hc h W D SP l s hz hs hd) a := ⟨_,hzG,rfl⟩
    rw [reference_wordGraph_image B hc h W D SP l s hz hs hd a ha,
      coreToAmbient_project B hc h W D SP l s hz hs hd z (interior_subset hzI)] at hm
    exact ⟨hzI,hm⟩
  · rintro ⟨hzI,hzG⟩
    have hImage : B.surface.project z ∈ coreToAmbient B hc h W D SP l s hz hs hd ''
        wordGraph (referenceNativeSurface B hc h W D SP l s hz hs hd) a := by
      rwa [reference_wordGraph_image B hc h W D SP l s hz hs hd a ha]
    obtain ⟨q,hqG,hq⟩ := hImage
    have hpI : (referenceNativeSurface B hc h W D SP l s hz hs hd).project z ∈
        (referenceNativeSurface B hc h W D SP l s hz hs hd).project ''
          interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain := ⟨z,hzI,rfl⟩
    have hpY : B.surface.project z ∈ filledInterior B hc h W D SP s := by
      rw [←coreToAmbient_image_interior B hc h W D SP l s hz hs hd]
      exact ⟨_,hpI,coreToAmbient_project B hc h W D SP l s hz hs hd z (interior_subset hzI)⟩
    have hqI : q ∈ (referenceNativeSurface B hc h W D SP l s hz hs hd).project ''
        interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain := by
      rw [←coreToAmbient_preimage_support B hc h W D SP l s hz hs hd]
      change coreToAmbient B hc h W D SP l s hz hs hd q ∈ filledInterior B hc h W D SP s
      rwa [hq]
    have heq : q=(referenceNativeSurface B hc h W D SP l s hz hs hd).project z :=
      coreToAmbient_interior_injective B hc h W D SP l s hz hs hd hqI hpI
        (hq.trans (coreToAmbient_project B hc h W D SP l s hz hs hd z (interior_subset hzI)).symm)
    refine ⟨hzI,?_⟩
    change (referenceNativeSurface B hc h W D SP l s hz hs hd).project z ∈
      wordGraph (referenceNativeSurface B hc h W D SP l s hz hs hd) a
    exact heq ▸ hqG

end WP.V5.Local.NativeCoreEmbedding
