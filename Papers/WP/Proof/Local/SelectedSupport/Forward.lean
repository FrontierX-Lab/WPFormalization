import Papers.WP.Proof.Local.SelectedSupport.CatalogGraph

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




/-- A tuple filling the actual native core selects a genuine nonannular
ambient WORD CLUSTER with EXACTLY the fixed physical support image. The
selected cluster, exclusion of the simple annular branch, whole graph
component and support equality are CONCLUSIONS, not source fields. Root
family E is ordinary explicit geometric data, discharged below. -/
theorem native_full_selects_ambient_cluster {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (hFull : wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a) :
    ∃ t : SupportCluster B hc h (shortBasedWords a) E,
      filledInterior B hc h (shortBasedWords a) E SP t=filledInterior B hc h W D SP s := by
  obtain ⟨p,hp,hImage⟩ := reference_word_hull_ambient_image B hc h W D SP l s hz hs hd a ha hFull
  have hUnion : (⋃ i, B.curves.trace (catalogCurve B hc h (shortBasedWords a) E i))=
      wordGraph B.surface a := catalogCurve_graph B hc h (shortBasedWords a) E
  obtain ⟨w,hpw⟩ := mem_iUnion.mp
    (show B.surface.project p ∈ ⋃ w : axialWords (shortBasedWords a),closedWordTrace B.surface w.val from hp.2)
  let c := wordCluster B hc h (shortBasedWords a) E w
  have hpC : p ∈ B.surface.project ⁻¹' carrier B (clusterCurves B hc h (shortBasedWords a) E c) := by
    apply mem_iUnion₂.mpr
    refine ⟨closedWordClass B.surface hc h B.curves (shortBasedWords a) E w,
      wordClass_mem_cluster B hc h (shortBasedWords a) E w,?_⟩
    rwa [closedWordClass_trace B.surface hc h B.curves (shortBasedWords a) E w]
  rcases cluster_dichotomy B hc h (shortBasedWords a) E c with hn | ⟨gamma,hcAnn,hSimple⟩
  · have hSelected := GraphOrbits.trace_cluster_component_hull_eq_support B hc
      (catalogCurve B hc h (shortBasedWords a) E) c
      (clusterSupport B hc h (shortBasedWords a) E SP c hn) p hpC
    rw [hUnion] at hSelected
    exact ⟨⟨c,hn⟩,hSelected.symm.trans hImage⟩
  · have hEmpty := AnnularHull.annular_cluster_component_hull_empty B hc l
      (catalogCurve B hc h (shortBasedWords a) E) c gamma hcAnn hSimple p hpC
    rw [hUnion] at hEmpty
    rw [hEmpty,image_empty] at hImage
    exact False.elim ((filledInterior_nonempty B hc h W D SP s).ne_empty hImage.symm)

/-- The ordinary primitive-root family is obtained INSIDE the proof on the
same original actual deck group. No new root/carrier/limit field is needed;
the actual matching nonannular support and roots are existential outputs. -/
theorem native_full_exists_ambient_cluster {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (hFull : wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a) :
    ∃ E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a),
      ∃ t : SupportCluster B hc h (shortBasedWords a) E,
        filledInterior B hc h (shortBasedWords a) E SP t=filledInterior B hc h W D SP s := by
  have haG : ∀ i, a i ∈ sourceDeck B.surface := fun i =>
    subgroupPSL_le (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) (ha i)
  obtain ⟨E⟩ := exists_wordRootFamily (sourceGroup B.surface h) (shortBasedWords a)
    (fun w hw => shortBasedWords_mem_group a _ haG w hw)
  exact ⟨E,native_full_selects_ambient_cluster B hc h W D SP l s hz hs hd a ha E hFull⟩

end WP.V5.Local.SelectedSupport
