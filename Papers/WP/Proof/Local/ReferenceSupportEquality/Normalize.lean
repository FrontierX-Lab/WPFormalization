import Papers.WP.Proof.Local.ReferenceSupportEquality.Exact
import Papers.WP.Proof.Local.PhysicalReindex.Carrier
import Papers.WP.Proof.Local.PhysicalReindex.Group
import Papers.WP.Proof.Local.SupportEvent.Subsets

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.ReferenceEquality
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets
open WP.V5.Local.TupleAnnular WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding
open WP.V5.Local.SupportConjugation
open WP.V5.Local.SupportEvent WP.V5.Local.PhysicalReindex WP.V5.Local.ClusterHulls
open WP.V5.Stage1.CoherentLift

/-- An arbitrary ORIGINAL primitive tuple with actual nonannular support
has one genuine reference normalization and a SAME physical support
presentation for the normalized tuple. Exact existing reference equality
supplies membership in that new presentation's own subgroup. The witness
precedes ALL roots/windows, and no equivariant/Borel choice is asserted. -/
theorem actual_primitive_tuple_reference_normalization
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (SP : SupportingPieceClassics B hc)
    {j : ℕ} (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(a.val i : PSL2))))
    (t : SupportCluster B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) E) :
    ∃g : Deck (sourceGroup B.surface h),
      let b:=conjugateTuple (sourceGroup B.surface h) j g⁻¹ a
      ∃D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(b.val i : PSL2))),
      ∃s : SupportCluster B hc h (shortBasedWords (fun i=>(b.val i : PSL2))) D,
        filledInterior B hc h (shortBasedWords (fun i=>(b.val i : PSL2))) D SP s=
          filledInterior B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) E SP t ∧
        (∀i,(b.val i : PSL2)∈subgroupPSL (sourceGroup B.surface h)
          (referenceStabilizer B hc h (shortBasedWords (fun i=>(b.val i : PSL2))) D SP s)) ∧
        ∀(x : ℍ) (R : ℝ),(∀i,dist x ((a.val i : PSL2)•x)≤R) →
          B.surface.project ((g : PSL2)⁻¹•x)=B.surface.project x ∧
          ∀i,dist ((g : PSL2)⁻¹•x) ((b.val i : PSL2)•((g : PSL2)⁻¹•x))≤R :=by
  obtain ⟨g,hg⟩:=tuple_has_own_support_conjugate B hc h SP l a E t
  let b:=conjugateTuple (sourceGroup B.surface h) j g⁻¹ a
  have hMem : ∀i,(b.val i : PSL2)∈subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) E SP t):=by
    have hm:=(tuple_membership_iff_generated_conjugate (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) E SP t)
      (fun i=>(a.val i : PSL2)) g).mpr hg
    simpa only [b,conjugateTuple,Subgroup.coe_mul,Subgroup.coe_inv,inv_inv] using hm
  have hOrig : physicalWordSupport B hc h SP
      (filledInterior B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) E SP t)
      (fun i=>(a.val i : PSL2)):=by
    refine ⟨E,?_⟩
    rw [filledImages_word_catalog]
    exact ⟨t,rfl⟩
  have hPhys : physicalWordSupport B hc h SP
      (filledInterior B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) E SP t)
      (fun i=>(b.val i : PSL2)):=by
    have hh:=(physicalWordSupport_conjugate_iff B hc h SP _ (fun i=>(a.val i : PSL2)) g⁻¹).mpr hOrig
    simpa only [b,conjugateTuple,Subgroup.coe_mul,Subgroup.coe_inv] using hh
  obtain ⟨D,hD⟩:=hPhys
  rw [filledImages_word_catalog] at hD
  obtain ⟨s,hs⟩:=hD
  have hSame : filledInterior B hc h (shortBasedWords (fun i=>(b.val i : PSL2))) D SP s=
      filledInterior B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) E SP t:=hs.symm
  have hStab:=referenceStabilizer_eq_of_same_image B hc h _ _ D E SP SP s t hSame
  refine ⟨g,D,s,hSame,?_,?_⟩
  · rw [hStab]
    exact hMem
  · intro x R hWindow
    constructor
    · have he:=project_deck B hc ((sourceDeckEquiv B.surface) g)⁻¹ x
      simpa only [←map_inv,sourceDeckEquiv_action,Subgroup.coe_inv] using he
    · intro i
      dsimp only [b,conjugateTuple]
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,inv_inv]
      change dist ((g : PSL2)⁻¹•x)
        (((g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2))•((g : PSL2)⁻¹•x))≤R
      calc
        _=dist ((g : PSL2)⁻¹•x) ((g : PSL2)⁻¹•((a.val i : PSL2)•x)):=by
          simp only [mul_smul,smul_inv_smul]
        _=dist x ((a.val i : PSL2)•x):=(isometry_smul ℍ ((g : PSL2)⁻¹)).dist_eq _ _
        _≤R:=hWindow i

end WP.V5.Stage1.ReferenceEquality
