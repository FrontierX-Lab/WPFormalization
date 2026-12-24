import Papers.WP.Proof.Local.SupportCosets.Reference

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Stage1.ReferenceEquality
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets

private theorem nonempty_choice_congr {X : Type u} {U V : Set X}
    (hU : U.Nonempty) (hV : V.Nonempty) (he : U=V) :hU.choose=hV.choose :=by
  subst V
  rfl

/-- The EXISTING reference point is selected from the literal physical
preimage set. Equal actual physical images therefore give the exact same
point, by equality of that predicate and proof irrelevance. No Borel or
transport-equivariance of a choice is asserted. -/
theorem referencePoint_eq_of_same_image
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W V : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (E : WordRootFamily (sourceGroup B.surface h) V) (P Q : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) (t : SupportCluster B hc h V E)
    (he : filledInterior B hc h W D P s=filledInterior B hc h V E Q t) :
    referencePoint B hc h W D P s=referencePoint B hc h V E Q t :=by
  have hl : liftedInterior B hc h W D P s=liftedInterior B hc h V E Q t:=congrArg (preimage B.surface.project) he
  exact nonempty_choice_congr (liftedInterior_nonempty B hc h W D P s)
    (liftedInterior_nonempty B hc h V E Q t) hl

/-- SAME image and the exact existing selector give the SAME literal
reference component, not merely an unspecified conjugate component. -/
theorem referenceLift_eq_of_same_image
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W V : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (E : WordRootFamily (sourceGroup B.surface h) V) (P Q : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) (t : SupportCluster B hc h V E)
    (he : filledInterior B hc h W D P s=filledInterior B hc h V E Q t) :
    referenceLift B hc h W D P s=referenceLift B hc h V E Q t :=by
  unfold referenceLift
  rw [referencePoint_eq_of_same_image B hc h W V D E P Q s t he]
  exact congrArg (fun U : Set ℍ=>connectedComponentIn U (referencePoint B hc h V E Q t))
    (congrArg (preimage B.surface.project) he)

/-- The full original reference stabilizers are equal for equal physical
images under the actual existing selector. No normalizer/group result is data. -/
theorem referenceStabilizer_eq_of_same_image
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W V : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (E : WordRootFamily (sourceGroup B.surface h) V) (P Q : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) (t : SupportCluster B hc h V E)
    (he : filledInterior B hc h W D P s=filledInterior B hc h V E Q t) :
    referenceStabilizer B hc h W D P s=referenceStabilizer B hc h V E Q t :=by
  exact congrArg (MulAction.stabilizer (Deck (sourceGroup B.surface h)))
    (referenceLift_eq_of_same_image B hc h W V D E P Q s t he)

end WP.V5.Stage1.ReferenceEquality
