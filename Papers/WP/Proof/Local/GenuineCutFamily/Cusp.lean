import Papers.WP.Proof.Local.GenuineCutFamily.Boundary
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses

/-! Ambient cusp-class incidence uses the TRUE finite-cut cusp-class map.
Primitive matrices are promoted by actual subgroup inclusion; a scalar
period match is not substituted for a labelled parabolic conjugacy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ReindexedCut
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CosetUnfolding WP.V5.CutComponentFamily WP.V5.ActualCutFibre
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut WP.Geometry.HyperbolicCusps

theorem pslConjugate_symm {Gamma:SurfaceGroup} {q g:Deck Gamma}
    (he:pslConjugateOrInverse q g) : pslConjugateOrInverse g q:=by
  obtain ⟨d,hd|hd⟩:=he
  · refine ⟨d⁻¹,Or.inl ?_⟩
    rw [hd]
    group
  · refine ⟨d⁻¹,Or.inr ?_⟩
    rw [hd]
    group

theorem pslConjugate_trans {Gamma:SurfaceGroup} {a b c:Deck Gamma}
    (hab:pslConjugateOrInverse a b) (hbc:pslConjugateOrInverse b c) :
    pslConjugateOrInverse a c:=by
  obtain ⟨d,hd|hd⟩:=hab <;> obtain ⟨e,he|he⟩:=hbc
  · refine ⟨e*d,Or.inl ?_⟩;rw [he,hd];group
  · refine ⟨e*d,Or.inr ?_⟩;rw [he,hd];group
  · refine ⟨e*d,Or.inr ?_⟩;rw [he,hd];group
  · refine ⟨e*d,Or.inl ?_⟩;rw [he,hd];group

theorem pslConjugate_inclusion {Gamma Delta:SurfaceGroup}
    (hSub:Gamma.val.group ≤ Delta.val.group) {q g:Deck Gamma}
    (he:pslConjugateOrInverse q g) :
    pslConjugateOrInverse (Subgroup.inclusion hSub q) (Subgroup.inclusion hSub g):=by
  obtain ⟨d,hd|hd⟩:=he
  · refine ⟨Subgroup.inclusion hSub d,Or.inl ?_⟩
    simpa only [map_mul,map_inv] using congrArg (Subgroup.inclusion hSub) hd
  · refine ⟨Subgroup.inclusion hSub d,Or.inr ?_⟩
    simpa only [map_mul,map_inv] using congrArg (Subgroup.inclusion hSub) hd

variable (B:BorderedGeometry.{u,v}) (h:DeckRegularity B.surface) (l:SL2Lift (sourceDeck B.surface))
local instance cuspRelabelDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance cuspRelabelFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group)) (z:ℍ) (hz:z∈cutOpen l.group F)

/-- Chosen representatives of the same ACTUAL cusp class are conjugate
or inverse in the ambient source group, including their original signs. -/
theorem promoted_cusp_conjugacy (c:ParabolicCuspClass (pieceGroup l.group F z)) :
    pslConjugateOrInverse
      (Subgroup.inclusion (subgroupPSL_le (sourceGroup B.surface h)
        (cutStabilizer (sourceGroup B.surface h) l F z))
        ((componentLift B h l F z).equivalence (cuspClassPrimitive (pieceGroup l.group F z) c).val))
      (l.equivalence (cuspClassPrimitive l.group (finiteCutCuspClassMap l.group F z hz c)).val):=by
  let gamma:=cuspClassPrimitive (pieceGroup l.group F z) c
  let eta:=cuspClassPrimitive l.group (finiteCutCuspClassMap l.group F z hz c)
  have he:(Quotient.mk _ (promotePieceParabolic l.group F z hz gamma):ParabolicCuspClass l.group)=
      Quotient.mk _ eta:=by
    change finiteCutCuspClassMap l.group F z hz (Quotient.mk _ gamma)=Quotient.mk _ eta
    rw [show (Quotient.mk _ gamma:ParabolicCuspClass (pieceGroup l.group F z))=c from Quotient.out_eq c]
    exact (Quotient.out_eq _).symm
  have hp:(l.equivalence (promotePieceParabolic l.group F z hz gamma).val:PSL2)=
      ((componentLift B h l F z).equivalence gamma.val:PSL2):=by
    rw [←l.projects,←(componentLift B h l F z).projects]
    rfl
  obtain ⟨d,hd|hd⟩:=(parabolicCuspClass_eq_iff l.group (promotePieceParabolic l.group F z hz gamma) eta).mp he
  · refine ⟨l.equivalence d,Or.inl ?_⟩
    have hh:=congrArg (fun q:l.group=>(l.equivalence q:PSL2)) hd
    apply Subtype.ext
    change (l.equivalence eta.val:PSL2)=(l.equivalence d:PSL2)*
      ((componentLift B h l F z).equivalence gamma.val:PSL2)*(l.equivalence d:PSL2)⁻¹
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,hp] using hh
  · refine ⟨l.equivalence d,Or.inr ?_⟩
    have hh:=congrArg (fun q:l.group=>(l.equivalence q:PSL2)) hd
    apply Subtype.ext
    change (l.equivalence eta.val:PSL2)=(l.equivalence d:PSL2)*
      ((componentLift B h l F z).equivalence gamma.val:PSL2)⁻¹*(l.equivalence d:PSL2)⁻¹
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,hp] using hh
end WP.V5.ReindexedCut
