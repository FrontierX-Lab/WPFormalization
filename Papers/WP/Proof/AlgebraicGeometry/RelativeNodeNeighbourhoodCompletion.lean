import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleGroundCompletion
import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeSchemeOrigin

/-! A residue-preserving original nodal chart identifies the actual completed fibre stalk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AdicCompletion CategoryTheory IsLocalRing
open WP.Geometry.NodeAlgebra WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {x : X}

local instance relativeNodeNeighbourhoodCompletionCommRing (K : Type) [Field K] :
    CommRing (CoordinateRing K) := Ideal.Quotient.commRing (nodeIdeal K)

private abbrev schemeCompletionAt (S : Scheme.{0}) (y : S) :=
  AdicCompletion (maximalIdeal (S.presheaf.stalk y)) (S.presheaf.stalk y)

private theorem originalNodeOrigin_groundModel (K : Type) [Field K] (y : NodeModel K) (hy : y = nodeOrigin K) :
    letI := (groundCompletedStalkScalar (nodeGround K) y).toAlgebra
    Nonempty (SplitNodeFormalRing K ≃ₐ[K] schemeCompletionAt (NodeModel K) y) := by
  subst y
  let O := (NodeModel K).presheaf.stalk (nodeOrigin K)
  let Oc := schemeCompletionAt (NodeModel K) (nodeOrigin K)
  let : Algebra K Oc := ((algebraMap O Oc).comp
    ((StructureSheaf.toStalk (CoordinateRing K) (nodeOrigin K)).hom.comp (algebraMap K (CoordinateRing K)))).toAlgebra
  obtain ⟨e, _, _⟩ := affineNodeSchemeOriginCompletion_presentation K
  let e₀ : SplitNodeFormalRing K ≃+* schemeCompletionAt (NodeModel K) (nodeOrigin K) := e.toRingEquiv
  have he (a : K) : e₀ (algebraMap K (SplitNodeFormalRing K) a) =
      groundCompletedStalkScalar (nodeGround K) (nodeOrigin K) a := by
    rw [groundCompletedStalkScalar, nodeGround, groundStalkScalar_affine]
    exact e.commutes a
  let := (groundCompletedStalkScalar (nodeGround K) (nodeOrigin K)).toAlgebra
  exact ⟨AlgEquiv.ofRingEquiv (f := e₀) he⟩

/-- The original common étale chart at a node supplies its split completed-stalk model after the residue maps become isomorphisms. -/
theorem nodeNeighbourhood_completedStalkModel (c : NodeNeighbourhood q x) [LocallyOfFiniteType q]
    (hCurve : Function.Surjective (ResidueField.map (c.toCurve.stalkMap c.point).hom))
    (hNode : Function.Surjective (ResidueField.map (c.toNode.stalkMap c.point).hom)) :
    letI := (groundCompletedStalkScalar q x).toAlgebra
    Nonempty (SplitNodeFormalRing K ≃ₐ[K] schemeCompletionAt X x) := by
  let : Etale c.toCurve := c.curveEtale
  let : Etale c.toNode := c.nodeEtale
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : IsLocallyNoetherian (NodeModel K) := inferInstance
  let := (groundCompletedStalkScalar (nodeGround K) (c.toNode c.point)).toAlgebra
  let := (groundCompletedStalkScalar (c.toCurve ≫ q) c.point).toAlgebra
  let := (groundCompletedStalkScalar q (c.toCurve c.point)).toAlgebra
  obtain ⟨e⟩ := originalNodeOrigin_groundModel K (c.toNode c.point) c.origin_point
  let En : schemeCompletionAt (NodeModel K) (c.toNode c.point) ≃ₐ[K] schemeCompletionAt c.U c.point :=
    AlgEquiv.ofRingEquiv (f := relativeEtaleStalkCompletionEquiv c.toNode c.point hNode) (fun a => by
      change relativeEtaleStalkCompletionEquiv c.toNode c.point hNode
          (groundCompletedStalkScalar (nodeGround K) (c.toNode c.point) a) =
        groundCompletedStalkScalar (c.toCurve ≫ q) c.point a
      rw [c.ground_square]
      exact relativeEtaleStalkCompletionEquiv_ground c.toNode (nodeGround K) c.point hNode a)
  let Ec : schemeCompletionAt X (c.toCurve c.point) ≃ₐ[K] schemeCompletionAt c.U c.point :=
    AlgEquiv.ofRingEquiv (f := relativeEtaleStalkCompletionEquiv c.toCurve c.point hCurve)
      (relativeEtaleStalkCompletionEquiv_ground c.toCurve q c.point hCurve)
  have result : letI := (groundCompletedStalkScalar q (c.toCurve c.point)).toAlgebra
      Nonempty (SplitNodeFormalRing K ≃ₐ[K] schemeCompletionAt X (c.toCurve c.point)) :=
    ⟨e.trans (En.trans Ec.symm)⟩
  exact Eq.ndrec (motive := fun y : X => letI := (groundCompletedStalkScalar q y).toAlgebra
    Nonempty (SplitNodeFormalRing K ≃ₐ[K] schemeCompletionAt X y)) result c.curve_point

end WP.AlgebraicGeometry
