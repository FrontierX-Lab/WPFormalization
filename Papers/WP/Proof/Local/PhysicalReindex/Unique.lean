import Papers.WP.Proof.Local.PhysicalReindex.Group

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.PhysicalCosets
open WP.V5.Local.FilledComponent WP.V5.Local.CarrierWords WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- At most ONE coset representative can carry an actual primitive tuple
whose ORIGINAL physical event is the fixed support. The statement imposes
no injectivity or positive-arity/noncyclic extra restriction. -/
theorem ambient_physical_coset_unique (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h W D)
    {j : ℕ} (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (ha : a ∈ ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j)
    (q r : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s)
    (hq : ∀ i, (q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2) ∈
      subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (hr : ∀ i, (r.out : PSL2)⁻¹*(a.val i : PSL2)*(r.out : PSL2) ∈
      subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) : q=r := by
  obtain ⟨E,hE⟩ := ha
  rw [filledImages_word_catalog] at hE
  obtain ⟨t,ht⟩ := hE
  have he := physical_support_reference_coset_unique B hc h W D SP s
    (fun i => (a.val i : PSL2)) E t ht.symm q.out r.out
    ((tuple_membership_iff_generated_conjugate _ _ _ q.out).mp hq)
    ((tuple_membership_iff_generated_conjugate _ _ _ r.out).mp hr)
  simpa only [QuotientGroup.out_eq'] using he

end WP.V5.Local.PhysicalReindex
