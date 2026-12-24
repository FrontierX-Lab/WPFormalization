import Papers.WP.Proof.Local.PhysicalReindex.Carrier
import Papers.WP.Proof.Local.PhysicalReindex.Unique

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
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets
open WP.V5.Local.FilledComponent WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Every ACTUAL primitive tuple satisfying the original fixed physical
support event is carried by one genuine conjugate of the independently fixed
reference subgroup, even when that reference uses a DIFFERENT word catalogue.
No desired carrier existence or tuple identity is a premise or source field. -/
theorem ambient_physical_conjugate_exists (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) {j : ℕ}
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (ha : a ∈ ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j) :
    ∃ g : Deck (sourceGroup B.surface h), ∀ i,
      (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈
        subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) := by
  obtain ⟨E,hE⟩ := ha
  rw [filledImages_word_catalog] at hE
  obtain ⟨t,ht⟩ := hE
  obtain ⟨g,hg⟩ := tuple_has_own_support_conjugate B hc h SP l a E t
  obtain ⟨k,hk⟩ := same_support_reference_translate B hc h W
    (shortBasedWords (fun i => (a.val i : PSL2))) D E SP l s t ht.symm
  let H := referenceStabilizer B hc h W D SP s
  have hStab : referenceStabilizer B hc h (shortBasedWords (fun i => (a.val i : PSL2))) E SP t=
      H.map (MulAut.conj k).toMonoidHom := by
    change MulAction.stabilizer (Deck (sourceGroup B.surface h)) (referenceLift B hc h _ E SP t)=_
    rw [←hk]
    exact MulAction.stabilizer_smul_eq_stabilizer_map_conj k _
  have hComp : (H.map (MulAut.conj k).toMonoidHom).map (MulAut.conj g).toMonoidHom=
      H.map (MulAut.conj (g*k)).toMonoidHom := by
    rw [Subgroup.map_map]
    apply congrArg (fun f : Deck (sourceGroup B.surface h) →* Deck (sourceGroup B.surface h) => H.map f)
    apply MonoidHom.ext
    intro b
    change g*(k*b*k⁻¹)*g⁻¹=(g*k)*b*(g*k)⁻¹
    group
  rw [hStab,hComp] at hg
  exact ⟨g*k,(tuple_membership_iff_generated_conjugate _ H _ (g*k)).mpr hg⟩

end WP.V5.Local.PhysicalReindex
