import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Support
import Papers.WP.Proof.Local.FullWordCut.AnnularClasses
import Papers.WP.Proof.Local.TupleAnnular.ShortWordBounds
import Papers.WP.Proof.Topology.IntrinsicCompletion.BoundarySlots

/-! The original normalized carrier construction uses the closed traces of
the actual based letters and products. Slots are intrinsic components, even
when two slots project to the same original geodesic. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set
open scoped UpperHalfPlane MatrixGroups

universe u v

namespace WP.V5.Stage1.FinitePrimitive
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.TupleAnnular
open WP.V5.Local.FullWordCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry

/-- The actual B ∪ B² trace, its annular geodesics, and the original
normalized intrinsic completions of the nonannular connected clusters.
The slot equivalence labels full intrinsic circles before projection. -/
theorem original_based_word_canonical_carriers
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
    {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i)) :
    let W := shortBasedWords a
    ∃ D : WordRootFamily (sourceGroup B.surface h) W,
      (⋃ γ ∈ closedWordCatalog B.surface hc h B.curves W D, B.curves.trace γ) =
          ⋃ w : axialWords W, closedWordTrace B.surface w.val ∧
      (∀ c : Cluster B hc h W D, Nonannular B hc h W D c ∨ Annular B hc h W D c) ∧
      (∀ (c : Cluster B hc h W D) (_hAnn : Annular B hc h W D c),
        ∃ γ ∈ annularClasses B hc h W D, clusterCurves B hc h W D c = {γ}) ∧
      ∀ (c : Cluster B hc h W D) (hNon : Nonannular B hc h W D c),
        let S := clusterSupport B hc h W D (originalSupportingPieces B hc l) c hNon
        let Q := S.piece
        let Y := Q.point '' intrinsicInterior Q.model
        Y = B.surface.project '' interior
          (closedGeodesicHull (liftedCarrierComponent B (clusterCurves B hc h W D c) S.liftComponent)) ∧
        frontier Y = (⋃ i, B.curves.trace (Q.primitiveProjection (Q.boundary.curve i))) ∧
        (∀ i : Fin Q.model.boundaries,
          Q.point '' Q.model.curves.trace (Q.boundary.curve i) =
            B.curves.trace (Q.primitiveProjection (Q.boundary.curve i))) ∧
        Nonempty (ConnectedComponents (intrinsicBoundary Q.model) ≃ Fin Q.model.boundaries) := by
  classical
  let W := shortBasedWords a
  obtain ⟨D⟩ := exists_wordRootFamily (sourceGroup B.surface h) W
    (shortBasedWords_mem_group a _ (fun i => (ha i).1))
  refine ⟨D, closedWordCatalog_trace B.surface hc h B.curves W D,
    cluster_dichotomy B hc h W D, ?_, ?_⟩
  · intro c hAnn
    obtain ⟨γ, hγ, hs⟩ := hAnn
    have hMem : γ ∈ catalog B hc h W D := by
      have hγc : γ ∈ clusterCurves B hc h W D c :=
        hγ.symm ▸ Finset.mem_singleton_self γ
      rw [clusterCurves, WP.Critical.ShortConfiguration.clusterPrimitives] at hγc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγc
      exact ((catalog B hc h W D).equivFin.symm i).property
    exact ⟨γ, Finset.mem_filter.mpr ⟨hMem, c, hγ, hs⟩, hγ⟩
  · intro c hNon S Q Y
    exact ⟨S.image_eq_hull, S.region.frontier_image,
      fun i => (WP.Critical.PantsCluster.intrinsicPiece_trace_projection Q (Q.boundary.curve i)).symm,
      ⟨WP.V5.Stage1.IntrinsicCompletion.componentIndex Q.model Q.boundary⟩⟩

/-- The original based-word carriers, with the complete physical support
construction supplied in the proof. -/
theorem original_based_word_canonical_carriers_with_support
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
    {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i)) :
    let W := shortBasedWords a
    ∃ SP : SupportingPieceClassics B hc,
    ∃ D : WordRootFamily (sourceGroup B.surface h) W,
      (⋃ γ ∈ closedWordCatalog B.surface hc h B.curves W D, B.curves.trace γ) =
          ⋃ w : axialWords W, closedWordTrace B.surface w.val ∧
      (∀ c : Cluster B hc h W D, Nonannular B hc h W D c ∨ Annular B hc h W D c) ∧
      (∀ (c : Cluster B hc h W D) (_hAnn : Annular B hc h W D c),
        ∃ γ ∈ annularClasses B hc h W D, clusterCurves B hc h W D c = {γ}) ∧
      ∀ (c : Cluster B hc h W D) (hNon : Nonannular B hc h W D c),
        let S := clusterSupport B hc h W D SP c hNon
        let Q := S.piece
        let Y := Q.point '' intrinsicInterior Q.model
        Y = B.surface.project '' interior
          (closedGeodesicHull (liftedCarrierComponent B (clusterCurves B hc h W D c) S.liftComponent)) ∧
        frontier Y = (⋃ i, B.curves.trace (Q.primitiveProjection (Q.boundary.curve i))) ∧
        (∀ i : Fin Q.model.boundaries,
          Q.point '' Q.model.curves.trace (Q.boundary.curve i) =
            B.curves.trace (Q.primitiveProjection (Q.boundary.curve i))) ∧
        Nonempty (ConnectedComponents (intrinsicBoundary Q.model) ≃ Fin Q.model.boundaries) :=
  ⟨originalSupportingPieces B hc l, original_based_word_canonical_carriers B hc h l a ha⟩

end WP.V5.Stage1.FinitePrimitive
