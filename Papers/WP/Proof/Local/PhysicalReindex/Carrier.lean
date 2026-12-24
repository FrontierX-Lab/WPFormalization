import Papers.WP.Proof.Local.SupportEvent.Zero
import Papers.WP.Proof.Local.PhysicalReindex.SameImage
import Papers.WP.Proof.Local.PhysicalReindex.Group
import Papers.WP.Proof.Local.CyclicCosets.Properties
import Papers.WP.Proof.Local.CarrierWords.SingleSupport
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.PhysicalCosets
open WP.V5.Local.FilledComponent WP.V5.Local.CarrierWords WP.V5.Local.CyclicSupport WP.V5.Local.CyclicCosets
open WP.V5.Local.SupportConjugation WP.V5.Stage1.NativeQuotient
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

/-- A physically nonannular word cluster of an ACTUAL primitive tuple has
one WHOLE based carrier in that very cluster's reference subgroup. Individual
free conjugacy classes are not used in place of a common based conjugator.
The cyclic branch derives nonsimplicity from the original cluster event. -/
theorem tuple_has_own_support_conjugate (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    {j : ℕ} (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i => (a.val i : PSL2))))
    (t : SupportCluster B hc h (shortBasedWords (fun i => (a.val i : PSL2))) E) :
    ∃ g : Deck (sourceGroup B.surface h),
      tupleGeneratedGroup (fun i => (a.val i : PSL2)) ≤
        ((referenceStabilizer B hc h (shortBasedWords (fun i => (a.val i : PSL2))) E SP t).map
          (MulAut.conj g).toMonoidHom).map (sourceGroup B.surface h).val.group.subtype := by
  let b : Fin j → PSL2 := fun i => (a.val i : PSL2)
  have hb : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (b i) := a.property.2
  have QH := quotientGeometrySpecification_of_lift (sourceGroup B.surface h) l
  by_cases hCyc : IsCyclic (tupleGeneratedGroup b)
  · obtain ⟨w0,hw⟩ := support_cluster_has_interior_word B hc h (shortBasedWords b) E SP t
    have hj : 0<j := by
      by_contra hn
      have hj0 : j=0 := by omega
      subst j
      exact physicalWordSupport_order_zero B hc h SP (filledInterior B hc h (shortBasedWords b) E SP t) b
        ⟨E,by rw [filledImages_word_catalog]; exact ⟨t,rfl⟩⟩
    obtain ⟨i,hi,hpair⟩ := cyclic_tuple_generated_by_entry _ b hj hb hCyc
    have hWords (w : PSL2) (hw : w ∈ shortBasedWords b) : w ∈ Subgroup.zpowers (b i) :=
      hi ▸ shortBasedWords_mem_generated b w hw
    have hSingle := cyclic_cluster_singleton B hc h (shortBasedWords b) E (b i) (hb i) hWords w0 t.val
    have hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves (shortBasedWords b) E w0) := by
      intro hs
      exact cluster_dichotomy_disjoint B hc h (shortBasedWords b) E t.val
        ⟨t.property,_,hSingle,hs⟩
    obtain ⟨s,g,hCarry,_⟩ := cyclic_nonsimple_reference_properties B hc h SP b hj hb hCyc E w0 hNS QH
    have hst : s=t := Subtype.ext
      ((cyclic_cluster_unique B hc h (shortBasedWords b) E (b i) (hb i) hWords w0 s.val).trans
        (cyclic_cluster_unique B hc h (shortBasedWords b) E (b i) (hb i) hWords w0 t.val).symm)
    subst s
    exact ⟨g,hCarry⟩
  · obtain ⟨s,hUnique,_⟩ := noncyclic_tuple_single_support_full_cut B hc h b (fun i => (hb i).1) E SP hCyc
    obtain ⟨d,g,hCarry⟩ := noncyclic_tuple_has_reference_conjugate B hc h b (fun i => (hb i).1) E SP QH hCyc
    have hdt : d=t := (hUnique d).trans (hUnique t).symm
    subst d
    exact ⟨g,hCarry⟩

end WP.V5.Local.PhysicalReindex
