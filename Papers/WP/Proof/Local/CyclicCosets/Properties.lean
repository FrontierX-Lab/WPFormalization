import Papers.WP.Proof.Local.CyclicCosets.Tuple

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.CyclicCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.CutTree WP.V5.Local.TupleAnnular WP.V5.Local.CyclicSupport
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

/-- Original cyclic nonsimple primitive tuples have one actual reference
carrier coset, no extra normalizer coset, actual root closure and ambient
PSL primitive equivalence. No conclusion is an interface field. -/
theorem cyclic_nonsimple_reference_properties
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (P : SupportingPieceClassics B hc) {j : ℕ} (a : Fin j → PSL2) (hj : 0 < j)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i)) (hcyc : IsCyclic (tupleGeneratedGroup a))
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) (w0 : axialWords (shortBasedWords a))
    (hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves (shortBasedWords a) D w0))
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h)) :
    ∃ (s : SupportCluster B hc h (shortBasedWords a) D) (g : Deck (sourceGroup B.surface h)),
      (tupleGeneratedGroup a ≤ ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj g).toMonoidHom).map
        (sourceGroup B.surface h).val.group.subtype) ∧
      (Subgroup.normalizer (referenceStabilizer B hc h (shortBasedWords a) D P s) = referenceStabilizer B hc h (shortBasedWords a) D P s) ∧
      (∀ b : Deck (sourceGroup B.surface h), ∀ m : ℕ, 0 < m → b^m ∈ referenceStabilizer B hc h (shortBasedWords a) D P s →
        b ∈ referenceStabilizer B hc h (shortBasedWords a) D P s) ∧
      (∀ b : referenceStabilizer B hc h (shortBasedWords a) D P s, RootClosed.Primitive b ↔
        IsPrimitiveIn (sourceGroup B.surface h).val.group ((b : Deck (sourceGroup B.surface h)) : PSL2)) ∧
      (∀ k : Deck (sourceGroup B.surface h),
        tupleGeneratedGroup a ≤ ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj k).toMonoidHom).map
          (sourceGroup B.surface h).val.group.subtype →
        (QuotientGroup.mk k : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h (shortBasedWords a) D P s) = QuotientGroup.mk g) := by
  obtain ⟨s,v,hCarryV,hMeet,hCut⟩ := cyclic_tuple_nonsimple_actual_carrier B hc h P a hj ha hcyc D w0 hNS
  obtain ⟨g,hEq⟩ := support_component_stabilizer_conjugate B hc h (shortBasedWords a) D P QH s v hMeet
  have hCarrier : tupleGeneratedGroup a ≤ ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj g).toMonoidHom).map
      (sourceGroup B.surface h).val.group.subtype := by rwa [← hEq]
  have hNormalizer : Subgroup.normalizer (referenceStabilizer B hc h (shortBasedWords a) D P s) = referenceStabilizer B hc h (shortBasedWords a) D P s := by
    apply normalizer_self_of_equiv_image _ (MulAut.conj g)
    rw [← hEq]
    exact cyclic_nonsimple_component_normalizer B hc h a hj ha hcyc D w0 P hNS v hCarryV
  refine ⟨s,g,hCarrier,hNormalizer,?_,?_,?_⟩
  · intro b m hm hp
    exact RootClosed.reference_stabilizer_root_closed B hc h (shortBasedWords a) D P s b m hm hp
  · intro b
    exact RootClosed.reference_primitive_iff_ambient_psl B hc h (shortBasedWords a) D P s b
  · intro k hk
    exact cyclic_nonsimple_reference_coset_unique B hc h a hj ha hcyc D w0 P hNS s k g hk hCarrier

end WP.V5.Local.CyclicCosets
