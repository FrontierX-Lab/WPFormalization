import Papers.WP.Proof.Local.CarrierPartition.Event

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.CarrierPartition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation WP.V5.Local.WordClusters
open WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.PhysicalCosets
open WP.V5.Local.CarrierWords WP.V5.Local.CyclicSupport
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- An ACTUAL primitive tuple has at most one nonannular word cluster.
No injectivity or positive-arity hypothesis is required; the latter follows
inside the cyclic branch from a genuine nonannular support. -/
theorem primitive_support_clusters_unique (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (s t : SupportCluster B hc h (shortBasedWords a) E) : s=t := by
  by_cases hCyc : IsCyclic (tupleGeneratedGroup a)
  · have hj : 0<j := by
      by_contra hn
      have hj0 : j=0 := by omega
      subst j
      exact physicalWordSupport_order_zero B hc h SP (filledInterior B hc h (shortBasedWords a) E SP s) a
        ⟨E,by rw [filledImages_word_catalog]; exact ⟨s,rfl⟩⟩
    obtain ⟨i,hi,_⟩ := cyclic_tuple_generated_by_entry _ a hj ha hCyc
    have hWords (w : PSL2) (hw : w ∈ shortBasedWords a) : w ∈ Subgroup.zpowers (a i) :=
      hi ▸ shortBasedWords_mem_generated a w hw
    obtain ⟨w0,_⟩ := support_cluster_has_interior_word B hc h (shortBasedWords a) E SP s
    exact Subtype.ext ((cyclic_cluster_unique B hc h (shortBasedWords a) E (a i) (ha i) hWords w0 s.val).trans
      (cyclic_cluster_unique B hc h (shortBasedWords a) E (a i) (ha i) hWords w0 t.val).symm)
  · obtain ⟨d,hUnique,_⟩ := noncyclic_tuple_single_support_full_cut B hc h a (fun i => (ha i).1) E SP hCyc
    exact (hUnique s).trans (hUnique t).symm

/-- The physical support EVENT is single-valued, independent of all
ordinary primitive root families or support-cluster indices used to present it. -/
theorem physicalWordSupport_unique (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i))
    (Y Z : Set B.surface.Point) (hY : physicalWordSupport B hc h SP Y a)
    (hZ : physicalWordSupport B hc h SP Z a) : Y=Z := by
  obtain ⟨E,hE⟩ := hY
  have hZ' := (physicalWordSupport_iff_given_roots B hc h SP Z a E).mp hZ
  rw [filledImages_word_catalog] at hE hZ'
  obtain ⟨s,hs⟩ := hE
  obtain ⟨t,ht⟩ := hZ'
  rw [hs,ht,primitive_support_clusters_unique B hc h SP a ha E s t]

end WP.V5.Local.CarrierPartition
