import Papers.WP.Proof.Local.PhysicalReindex.Existence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.FilledComponent
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

lemma tuple_membership_coset_out (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    {j : ℕ} (a : Fin j → PSL2) (g : Deck Gamma)
    (hg : ∀ i, (g : PSL2)⁻¹*a i*(g : PSL2) ∈ subgroupPSL Gamma H) :
    ∀ i, (((QuotientGroup.mk g : Deck Gamma ⧸ H).out : Deck Gamma) : PSL2)⁻¹*a i*
      (((QuotientGroup.mk g : Deck Gamma ⧸ H).out : Deck Gamma) : PSL2) ∈ subgroupPSL Gamma H := by
  obtain ⟨b,hb⟩ := QuotientGroup.mk_out_eq_mul H g
  have he : (((QuotientGroup.mk g : Deck Gamma ⧸ H).out : Deck Gamma) : PSL2)=
      (g : PSL2)*((b : Deck Gamma) : PSL2) := congrArg (fun c : Deck Gamma => (c : PSL2)) hb
  have hm : ((b : Deck Gamma) : PSL2) ∈ subgroupPSL Gamma H := ⟨b.val,b.property,rfl⟩
  intro i
  rw [he]
  have hval : ((g : PSL2)*((b : Deck Gamma) : PSL2))⁻¹*a i*((g : PSL2)*((b : Deck Gamma) : PSL2))=
      ((b : Deck Gamma) : PSL2)⁻¹*((g : PSL2)⁻¹*a i*(g : PSL2))*((b : Deck Gamma) : PSL2) := by group
  rw [hval]
  exact (subgroupPSL Gamma H).mul_mem ((subgroupPSL Gamma H).mul_mem
    ((subgroupPSL Gamma H).inv_mem hm) (hg i)) hm

/-- Actual fixed-support tuples have exactly one genuine reference coset.
The representative property is proved for the library's fixed q.out; no
geometric equivariance of an arbitrary chosen representative is assumed. -/
theorem ambient_physical_coset_exists_unique (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) {j : ℕ}
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (ha : a ∈ ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j) :
    ∃! q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s,
      ∀ i, (q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2) ∈
        subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) := by
  obtain ⟨g,hg⟩ := ambient_physical_conjugate_exists B hc h W D SP l s a ha
  refine ⟨QuotientGroup.mk g,tuple_membership_coset_out _ _ _ g hg,?_⟩
  intro q hq
  exact ambient_physical_coset_unique B hc h W D SP s a ha q (QuotientGroup.mk g) hq
    (tuple_membership_coset_out _ _ _ g hg)

end WP.V5.Local.PhysicalReindex
