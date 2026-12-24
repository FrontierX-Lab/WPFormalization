import Papers.WP.Proof.Local.NativeWordHull.CompactImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeWordHull
open WP.V5.Local.TupleAnnular WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.BoundaryWords WP.V5.Local.NativeCoreEmbedding WP.V5.Local.SupportConjugation
open WP.V5.Local.FilledComponent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL
open WP.External.ShortFillingGeometry WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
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




include l hz hs hd

/-- The ORIGINAL ambient word graph has a genuine clopen partition by
membership in the SAME actual support. This follows from the real native
compact graph partition and exact core map/preimage, not a support field. -/
theorem reference_support_clopen_in_wordGraph {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) :
    IsClopen {p : wordGraph B.surface a | p.val ∈ filledInterior B hc h W D SP s} := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let N := referenceNativeSurface B hc h W D SP l s hz hs hd
  let BN := FiniteCut.OriginalBD.borderedGeometry l.group (fullCutSL B hc h W D SP l)
    (referencePoint B hc h W D SP s) hz (source_lift_finite_area B.surface hc l) hs hd
  let hn := reference_native_regularity B hc h W D SP l s hz hs hd
  have hCore : N.domain=CoreCover.coreDomain (sourceDeck N) := by
    rw [reference_native_sourceDeck,reference_native_domain]
  have han : ∀ i, a i ∈ sourceDeck N := by rwa [reference_native_sourceDeck]
  obtain ⟨E⟩ := exists_wordRootFamily (sourceGroup N hn) (shortBasedWords a)
    (fun w hw => shortBasedWords_mem_group a _ han w hw)
  let G := coreClosedWordCatalog N BN.curves hn hCore (shortBasedWords a) E
  have hTr : carrier BN G=wordGraph N a :=
    coreClosedWordCatalog_trace N BN.curves hn hCore (shortBasedWords a) E
  let f := coreToAmbient B hc h W D SP l s hz hs hd
  have hf : Continuous f := (sourceIsometry B.surface hc l).continuous.comp
    (FiniteCut.closedPieceAmbientMap_continuous l.group (fullCutSL B hc h W D SP l)
      (referencePoint B hc h W D SP s))
  have hpre : f ⁻¹' filledInterior B hc h W D SP s=intrinsicInterior BN :=
    coreToAmbient_preimage_support B hc h W D SP l s hz hs hd
  apply compact_partition_image_clopen f hf (interiorTraceGraph BN G) (boundaryTraceGraph BN G)
    (carrier_isCompact BN _) (carrier_isCompact BN _)
  · rw [←image_union,←carrier_partition,hTr]
    exact reference_wordGraph_image B hc h W D SP l s hz hs hd a ha
  · intro x hx
    change x ∈ f ⁻¹' filledInterior B hc h W D SP s
    rw [hpre]
    exact interiorTraceGraph_subset BN G hx
  · intro x hx hi
    have hxI : x ∈ intrinsicInterior BN := hpre.subset hi
    exact Set.disjoint_left.mp (intrinsicInterior_disjoint_intrinsicBoundary BN) hxI
      (boundaryTraceGraph_subset BN G hx)

end WP.V5.Local.NativeWordHull
