import Papers.WP.Proof.Local.EnclosingCarrierRecord.Pair
import Papers.WP.Proof.Local.ReferenceSupportEquality.Normalize

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Stage1.OverlapCover
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.BasedCarrier WP.V5.Local.TupleAnnular WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.FixedTuple WP.V5.Local.ClusterHulls
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)

/-- Genuine arbitrary ORIGINAL primitive tuples, with physical nonannular
supports and actual windows, enter ONE bounded preassigned record. The
former reference-subgroup premises are discharged by the actual canonical
one-root theorem and exact same-image reference dictionary. -/
theorem original_overlapping_tuples_enter_bounded_record {j : ℕ} (hj : 1≤j)
    (a b : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(a.val i : PSL2))))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(b.val i : PSL2))))
    (P Q SP : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) D)
    (t : SupportCluster B hc h (shortBasedWords (fun i=>(b.val i : PSL2))) E)
    (hOver : (filledInterior B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) D P s∩
      filledInterior B hc h (shortBasedWords (fun i=>(b.val i : PSL2))) E Q t).Nonempty)
    (x y : ℍ) (R : ℝ) (ha : ∀i,dist x ((a.val i : PSL2)•x)≤R)
    (hb : ∀i,dist y ((b.val i : PSL2)•y)≤R) :
    let Lambda:=2*R*(2*(j : ℝ)+(2*(j : ℝ))^2)
    ∃Y : PhysicalBoundedCarrier B hc SP (4*Lambda) (4*Lambda),
      let q:=carrierRecord B hc l beta SP Y.val
      let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
      ∃d e : sourceDeck B.surface,
        (B.surface.project ((d : PSL2)⁻¹•x)=B.surface.project x ∧
          infDist ((d : PSL2)⁻¹•x) S.domain≤R/2 ∧
          (∀i,IsPrimitiveIn (sourceDeck S) ((d : PSL2)⁻¹*(a.val i : PSL2)*(d : PSL2))) ∧
          Function.Injective (fun i=>(d : PSL2)⁻¹*(a.val i : PSL2)*(d : PSL2)) ∧
          ∀i,dist ((d : PSL2)⁻¹•x)
            (((d : PSL2)⁻¹*(a.val i : PSL2)*(d : PSL2))•((d : PSL2)⁻¹•x))≤R) ∧
        (B.surface.project ((e : PSL2)⁻¹•y)=B.surface.project y ∧
          infDist ((e : PSL2)⁻¹•y) S.domain≤R/2 ∧
          (∀i,IsPrimitiveIn (sourceDeck S) ((e : PSL2)⁻¹*(b.val i : PSL2)*(e : PSL2))) ∧
          Function.Injective (fun i=>(e : PSL2)⁻¹*(b.val i : PSL2)*(e : PSL2)) ∧
          ∀i,dist ((e : PSL2)⁻¹•y)
            (((e : PSL2)⁻¹*(b.val i : PSL2)*(e : PSL2))•((e : PSL2)⁻¹•y))≤R) :=by
  obtain ⟨g,D',s',hs',hMemA,hWinA⟩:=ReferenceEquality.actual_primitive_tuple_reference_normalization B hc h l P a D s
  obtain ⟨k,E',t',ht',hMemB,hWinB⟩:=ReferenceEquality.actual_primitive_tuple_reference_normalization B hc h l Q b E t
  let a':=conjugateTuple (sourceGroup B.surface h) j g⁻¹ a
  let b':=conjugateTuple (sourceGroup B.surface h) j k⁻¹ b
  have hOv : (filledInterior B hc h (shortBasedWords (fun i=>(a'.val i : PSL2))) D' P s'∩
      filledInterior B hc h (shortBasedWords (fun i=>(b'.val i : PSL2))) E' Q t').Nonempty:=by
    rw [hs',ht'];exact hOver
  have hInjA : Function.Injective (fun i=>(a'.val i : PSL2)):=Subtype.val_injective.comp a'.property.1
  have hInjB : Function.Injective (fun i=>(b'.val i : PSL2)):=Subtype.val_injective.comp b'.property.1
  obtain ⟨Y,_hContains,d,e,hd,he⟩:=EnclosingRecord.overlapping_reference_tuples_enter_same_bounded_record
    B hc h l beta hj (fun i=>(a'.val i : PSL2)) (fun i=>(b'.val i : PSL2)) D' E' P Q SP s' t'
    hMemA hMemB a'.property.2 b'.property.2 hInjA hInjB hOv
    ((g : PSL2)⁻¹•x) ((k : PSL2)⁻¹•y) R (hWinA x R ha).2 (hWinB y R hb).2
  let q:=carrierRecord B hc l beta SP Y.val
  let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
  have compose (aa : PrimitiveDeckTuple (sourceGroup B.surface h) j)
      (gg : Deck (sourceGroup B.surface h)) (dd : sourceDeck B.surface) (z : ℍ)
      (hRoot : infDist ((dd : PSL2)⁻¹•((gg : PSL2)⁻¹•z)) S.domain≤R/2)
      (hPrim : ∀i,IsPrimitiveIn (sourceDeck S)
        ((dd : PSL2)⁻¹*((conjugateTuple (sourceGroup B.surface h) j gg⁻¹ aa).val i : PSL2)*(dd : PSL2)))
      (hInj : Function.Injective (fun i=>(dd : PSL2)⁻¹*
        ((conjugateTuple (sourceGroup B.surface h) j gg⁻¹ aa).val i : PSL2)*(dd : PSL2)))
      (hW : ∀i,dist ((dd : PSL2)⁻¹•((gg : PSL2)⁻¹•z))
        (((dd : PSL2)⁻¹*((conjugateTuple (sourceGroup B.surface h) j gg⁻¹ aa).val i : PSL2)*(dd : PSL2))•
          ((dd : PSL2)⁻¹•((gg : PSL2)⁻¹•z)))≤R) :
      ∃delta : sourceDeck B.surface,
        B.surface.project ((delta : PSL2)⁻¹•z)=B.surface.project z ∧
        infDist ((delta : PSL2)⁻¹•z) S.domain≤R/2 ∧
        (∀i,IsPrimitiveIn (sourceDeck S) ((delta : PSL2)⁻¹*(aa.val i : PSL2)*(delta : PSL2))) ∧
        Function.Injective (fun i=>(delta : PSL2)⁻¹*(aa.val i : PSL2)*(delta : PSL2)) ∧
        ∀i,dist ((delta : PSL2)⁻¹•z)
          (((delta : PSL2)⁻¹*(aa.val i : PSL2)*(delta : PSL2))•((delta : PSL2)⁻¹•z))≤R :=by
    let gg' : sourceDeck B.surface:=⟨(gg : PSL2),by
      simpa only [sourceGroup,SubgroupState.group] using gg.property⟩
    let delta : sourceDeck B.surface:=gg'*dd
    have hX : (delta : PSL2)⁻¹•z=(dd : PSL2)⁻¹•((gg : PSL2)⁻¹•z):=by
      simp only [delta,gg',Subgroup.coe_mul,mul_inv_rev,mul_smul]
    have hA : (fun i=>(delta : PSL2)⁻¹*(aa.val i : PSL2)*(delta : PSL2))=
        (fun i=>(dd : PSL2)⁻¹*((conjugateTuple (sourceGroup B.surface h) j gg⁻¹ aa).val i : PSL2)*(dd : PSL2)):=by
      funext i
      simp only [delta,gg',conjugateTuple,Subgroup.coe_mul,Subgroup.coe_inv,inv_inv,mul_inv_rev,mul_assoc]
    refine ⟨delta,?_,?_,?_,?_,?_⟩
    · have hp:=project_deck B hc ((sourceDeckEquiv B.surface) delta)⁻¹ z
      simpa only [←map_inv,sourceDeckEquiv_action,Subgroup.coe_inv] using hp
    · rw [hX];exact hRoot
    · intro i
      rw [congrFun hA i]
      exact hPrim i
    · rw [hA];exact hInj
    · intro i
      rw [hX,congrFun hA i]
      exact hW i
  obtain ⟨delta,hdelta⟩:=compose a g d x hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
  obtain ⟨epsilon,hepsilon⟩:=compose b k e y he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2
  exact ⟨Y,delta,epsilon,hdelta,hepsilon⟩

end WP.V5.Stage1.OverlapCover
