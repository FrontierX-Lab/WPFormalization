import Papers.WP.Proof.Local.JointAreaSource.Budgets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.JointAreaSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEvent WP.V5.Local.CyclicSupport WP.V5.Local.CutTree
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCut WP.V5.Local.TupleAnnular
open WP.V5.Local.SupportCosets WP.V5.Local.CarrierPartition WP.V5.Local.SupportConjugation
open WP.V5.Stage1.FinitePrimitive
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry

/-- Full source Lemma W.2, positive order and distinct ambient primitives.
Raw supporting/root data are existential in the public conclusion. The
actual subgroup is INCLUDED in one actual lifted carrier; it is not
identified with that carrier's generally larger pi1. Every quantitative
clause uses the SAME original B union B² word graph and the exact 2Lambda0.
No cylinder, area, model, uniqueness or error conclusion is an input. -/
theorem full_source_short_based_words
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (j : ℕ) (hj : 1 ≤ j) (R : ℝ)
    (a : Fin j → PSL2)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i))
    (hinj : Function.Injective a) (hshort : ∀ i, displacement (a i) ≤ R) :
    FullSourceW2 B hc h j R a := by
  classical
  have hj' : 0 < j := hj
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist UpperHalfPlane.I ((a ⟨0,hj'⟩) • UpperHalfPlane.I)).trans
    (hshort ⟨0,hj'⟩)
  let P := originalSupportingPieces B hc l
  obtain ⟨D⟩ := exists_wordRootFamily (sourceGroup B.surface h) (shortBasedWords a)
    (shortBasedWords_mem_group a _ (fun i => (ha i).1))
  rcases primitive_tuple_qualitative_support B hc h P a hj' ha hinj D with helem | hminimal
  · exact Or.inl helem
  · obtain ⟨s,v,hunique,hcarry,hmeet,hcut,hmin⟩ := hminimal
    obtain ⟨z0,_hzR,hzU,hregion⟩ := component_meeting_support_eq B hc h (shortBasedWords a) D P v s hmeet
    have hcarry' : tupleGeneratedGroup a ≤
        (liftedSupportStabilizer B hc h (shortBasedWords a) D P s z0).map
          (sourceGroup B.surface h).val.group.subtype := by
      rwa [← componentStabilizer_eq_liftedSupportStabilizer B hc h (shortBasedWords a) D P v s z0 hregion]
    have hself : physicalWordSupport B hc h P (filledInterior B hc h (shortBasedWords a) D P s) a :=
      ⟨D, by rw [filledImages_word_catalog]; exact ⟨s,rfl⟩⟩
    have hyunique (P' : SupportingPieceClassics B hc) (Z : Set B.surface.Point) :
        physicalWordSupport B hc h P' Z a ↔ Z=filledInterior B hc h (shortBasedWords a) D P s := by
      rw [WP.V5.SupportCreator.physicalWordSupport_creator_iff B hc h P' P Z a]
      constructor
      · intro hZ
        exact physicalWordSupport_unique B hc h P a ha Z _ hZ hself
      · intro hZ
        rwa [hZ]
    have hconn : IsConnected (filledInterior B hc h (shortBasedWords a) D P s) :=
      ⟨filledInterior_nonempty B hc h (shortBasedWords a) D P s,
        (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.image_connected⟩
    have hb := actual_tuple_cluster_area_perimeter_complexity B hc h l a D R hR hshort s
    refine Or.inr ⟨P,D,s,z0,hconn,hzU,hcarry',hunique,hcut,hyunique,hmin,?_,?_,hb⟩
    · intro b m hm hpow
      exact WP.V5.Local.RootClosed.lifted_filled_stabilizer_root_closed B hc h
        (shortBasedWords a) D P s z0 hzU b m hm hpow
    · intro b
      exact WP.V5.Local.RootClosed.lifted_filled_primitive_iff_ambient_psl B hc h
        (shortBasedWords a) D P s z0 hzU b

end WP.V5.Stage1.JointAreaSource
