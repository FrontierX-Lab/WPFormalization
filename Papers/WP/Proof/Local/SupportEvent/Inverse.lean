import Papers.WP.Proof.Local.SupportEvent.Subsets
import Papers.WP.Proof.Local.TupleTransport.Conjugate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.SupportEvent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.SupportCosets WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FixedTuple WP.V5.Local.TupleTransport WP.V5.Local.SupportEquivalence
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

lemma inverse_conjugated_tuple_val (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H)
    (j : ℕ) (g : Deck Gamma)
    (a : {a : PrimitiveDeckTuple Gamma j //
      ∀ i, (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈ subgroupPSL Gamma H}) (i : Fin j) :
    (((conjugatedSubgroupTupleEquiv Gamma H hRoot j g).symm a).val i : PSL2)=
      (g : PSL2)⁻¹*(a.val.val i : PSL2)*(g : PSL2) := by
  have he := conjugatedSubgroupTupleEquiv_val Gamma H hRoot j g
    ((conjugatedSubgroupTupleEquiv Gamma H hRoot j g).symm a) i
  rw [Equiv.apply_symm_apply] at he
  calc
    _=(g : PSL2)⁻¹*((g : PSL2)*
        (((conjugatedSubgroupTupleEquiv Gamma H hRoot j g).symm a).val i : PSL2)*(g : PSL2)⁻¹)*(g : PSL2) := by group
    _=_ := by rw [←he]

/-- The inverse intrinsic support test is EXACTLY the original ambient
physical event, proved by literal tuple coordinates and actual simultaneous
deck conjugacy. No support-equivariance or assignment field is assumed. -/
theorem inverse_local_support_iff_ambient (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D)
    (hRoot : ∀ b : Deck (sourceGroup B.surface h), ∀ m : ℕ, 0 < m →
      b^m ∈ referenceStabilizer B hc h W D SP s → b ∈ referenceStabilizer B hc h W D SP s)
    (j : ℕ) (g : Deck (sourceGroup B.surface h))
    (a : {a : PrimitiveDeckTuple (sourceGroup B.surface h) j // ∀ i,
      (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈
        subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)}) :
    (conjugatedSubgroupTupleEquiv (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) hRoot j g).symm a ∈
      ambientSupportSubset B hc h W D SP s j ↔
        a.val ∈ ambientPhysicalTupleSubset B hc h SP
          (WP.V5.Local.FilledComponent.filledInterior B hc h W D SP s) j := by
  have he : (fun i => (((conjugatedSubgroupTupleEquiv (sourceGroup B.surface h)
      (referenceStabilizer B hc h W D SP s) hRoot j g).symm a).val i : PSL2))=
      (fun i => (g : PSL2)⁻¹*(a.val.val i : PSL2)*(g : PSL2)) := by
    funext i
    exact inverse_conjugated_tuple_val _ _ hRoot j g a i
  change physicalWordSupport B hc h SP (WP.V5.Local.FilledComponent.filledInterior B hc h W D SP s)
    (fun i => (((conjugatedSubgroupTupleEquiv (sourceGroup B.surface h)
      (referenceStabilizer B hc h W D SP s) hRoot j g).symm a).val i : PSL2)) ↔
    physicalWordSupport B hc h SP (WP.V5.Local.FilledComponent.filledInterior B hc h W D SP s)
      (fun i => (a.val.val i : PSL2))
  rw [he]
  simpa only [Subgroup.coe_inv,inv_inv] using physicalWordSupport_conjugate_iff B hc h SP
    (WP.V5.Local.FilledComponent.filledInterior B hc h W D SP s) (fun i => (a.val.val i : PSL2)) g⁻¹

end WP.V5.Local.SupportEvent
