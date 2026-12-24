import Papers.WP.Proof.Local.CarrierWords.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.CarrierWords
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.WordClusters
open WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut WP.V5.Local.Complement
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCut WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

theorem shortBasedWords_mem_generated {j : ℕ} (a : Fin j → PSL2) (w : PSL2)
    (hw : w ∈ shortBasedWords a) : w ∈ tupleGeneratedGroup a := by
  rcases Finset.mem_union.mp hw with hb | hp
  · exact Subgroup.subset_closure hb
  · obtain ⟨b,hb,c,hc,he⟩ := Finset.mem_mul.mp hp
    rw [← he]
    exact (tupleGeneratedGroup a).mul_mem (Subgroup.subset_closure hb) (Subgroup.subset_closure hc)

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) {j : ℕ} (a : Fin j → PSL2)
  (hGamma : ∀ i, a i ∈ (sourceGroup B.surface h).val.group)
  (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
  (P : SupportingPieceClassics B hc)
include hGamma

/-- All actual axial B∪B² words use the SAME actual nonannular support
cluster or a literal formal boundary slot of this same intrinsic piece.
The based whole subgroup remains in the same actual component stabilizer. -/
theorem noncyclic_tuple_same_support_word_coverage
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃ (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P))
      (s : SupportCluster B hc h (shortBasedWords a) D),
      (tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
        (fullCutAxes B hc h (shortBasedWords a) D P) c).map (sourceGroup B.surface h).val.group.subtype) ∧
      (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) c ⊆
        liftedInterior B hc h (shortBasedWords a) D P s) ∧
      ∀ w : axialWords (shortBasedWords a), wordCluster B hc h (shortBasedWords a) D w = s.val ∨
        ∃ k : Fin (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.model.boundaries,
          closedWordClass B.surface hc h B.curves (shortBasedWords a) D w =
            (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.primitiveProjection
              ((clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.boundary.curve k) := by
  obtain ⟨c,hcS,s,hs,hmeet⟩ := noncyclic_common_component_meets_support B hc h a hGamma D P hn
  let s' : SupportCluster B hc h (shortBasedWords a) D := ⟨s,hs⟩
  have hR := component_meeting_support_subset B hc h (shortBasedWords a) D P c s' hmeet
  refine ⟨c,s',hcS,hR,?_⟩
  intro w
  have hmem : w.val ∈ tupleGeneratedGroup a :=
    shortBasedWords_mem_generated a w.val (Finset.mem_filter.mp w.property).1
  obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp (hcS hmem)
  have he' : b = axialWordDeck D w := Subtype.ext he
  have hfix : axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h)
      (fullCutAxes B hc h (shortBasedWords a) D P) c := he' ▸ hb
  rcases cluster_dichotomy B hc h (shortBasedWords a) D (wordCluster B hc h (shortBasedWords a) D w) with hnw | haw
  · exact Or.inl (nonannular_word_uses_same_support B hc h (shortBasedWords a) D P c s' hR w hfix hnw)
  · exact Or.inr (annular_word_is_same_support_boundary B hc h (shortBasedWords a) D P c s' hR w hfix haw)

end WP.V5.Local.CarrierWords
