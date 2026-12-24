import Papers.WP.Proof.Local.CarrierWords.Catalog

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierWords
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FullWordCut WP.V5.Local.Complement WP.V5.Local.FilledComponent
open WP.V5.Local.SupportCut WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) {j : ℕ} (a : Fin j → PSL2)
  (hGamma : ∀ i, a i ∈ (sourceGroup B.surface h).val.group)
  (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
  (P : SupportingPieceClassics B hc)
include hGamma

/-- The ORIGINAL noncyclic based B∪B² catalog has exactly one nonannular
cluster. Its full geometric cut is exactly that actual piece's projected
formal boundary classes, retaining all potentially duplicate native slots. -/
theorem noncyclic_tuple_single_support_full_cut
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃ s : SupportCluster B hc h (shortBasedWords a) D,
      (∀ d : SupportCluster B hc h (shortBasedWords a) D, d = s) ∧
      (fullCutClasses B hc h (shortBasedWords a) D P =
        boundaryClasses (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece) ∧
      ∃ c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P),
        (tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
          (fullCutAxes B hc h (shortBasedWords a) D P) c).map (sourceGroup B.surface h).val.group.subtype) ∧
        componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) c ⊆
          liftedInterior B hc h (shortBasedWords a) D P s := by
  obtain ⟨c,s,hcS,hR,hcoverage⟩ := noncyclic_tuple_same_support_word_coverage B hc h a hGamma D P hn
  have hfix (w : axialWords (shortBasedWords a)) : axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h)
      (fullCutAxes B hc h (shortBasedWords a) D P) c := by
    have hm := shortBasedWords_mem_generated a w.val (Finset.mem_filter.mp w.property).1
    obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp (hcS hm)
    have he' : b = axialWordDeck D w := Subtype.ext he
    exact he' ▸ hb
  refine ⟨s,?_,full_cut_eq_same_support_boundary B hc h (shortBasedWords a) D P c s hR hfix,c,hcS,hR⟩
  intro d
  exact Subtype.ext (all_nonannular_clusters_equal B hc h (shortBasedWords a) D P c s hR hfix d.val d.property)

/-- Geometric cuts have at most as many classes as genuine formal sides;
two formal boundary slots projecting to one geodesic are not identified. -/
theorem noncyclic_tuple_cut_card_le_formal_boundaries
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃ s : SupportCluster B hc h (shortBasedWords a) D,
      (fullCutClasses B hc h (shortBasedWords a) D P).card ≤
        (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.model.boundaries := by
  obtain ⟨s,huniq,heq,hcommon⟩ := noncyclic_tuple_single_support_full_cut B hc h a hGamma D P hn
  refine ⟨s,?_⟩
  rw [heq]
  exact (Finset.card_image_le).trans (by simp)

end WP.V5.Local.CarrierWords
