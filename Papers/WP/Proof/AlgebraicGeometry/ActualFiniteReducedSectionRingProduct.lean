import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialDivisorCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionEvaluation

/-! The ring of original finite reduced conductor sections is the product of the
residue fields, with the literal evaluations on the original rational points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [Finite ↥X] [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]

private def evaluations : Γ(X, ⊤) →+* (X → K) :=
  RingHom.pi fun i => (evaluation (finiteReducedScheme_rationalPoint q i)).hom

set_option maxHeartbeats 2200000 in
-- The additive equivalence is already built from evaluation at the same rational points.
private theorem evaluations_bijective : Function.Bijective (evaluations q) := by
  let Points (_ : ↥X) := Spec (CommRingCat.of K)
  let h := (finiteReducedScheme_rationalPoints_isColimit q).some
  let E : (∐ Points) ≅ X := (colimit.isColimit (Discrete.functor Points)).coconePointUniqueUpToIso h
  have hE (i : X) : Sigma.ι Points i ≫ E.hom = finiteReducedScheme_rationalPoint q i :=
    (colimit.isColimit (Discrete.functor Points)).comp_coconePointUniqueUpToIso_hom h ⟨i⟩
  have hGround (i : X) : (Sigma.ι Points i ≫ E.hom) ≫ q = 𝟙 _ := by
    rw [hE i]
    exact finiteReducedScheme_rationalPoint_ground q i
  let j := actualRationalCoproductGlobalSectionsEquiv q E hGround
  have he : (evaluations q : Γ(X, ⊤) → (X → K)) = j := by
    funext s i
    change evaluation (finiteReducedScheme_rationalPoint q i) s =
      evaluation (Sigma.ι Points i ≫ E.hom) s
    rw [hE i]
  exact he.symm ▸ j.bijective

/-- The literal evaluation maps identify the original section ring with the
pointwise ring of scalars on the finite reduced scheme. -/
def actualFiniteReducedSectionRingProduct : Γ(X, ⊤) ≃+* (X → K) :=
  RingEquiv.ofBijective (evaluations q) (evaluations_bijective q)

/-- This decomposition on the top open uses the original rational evaluation. -/
theorem actualFiniteReducedSectionRingProduct_apply (s : Γ(X, ⊤)) (i : X) :
    actualFiniteReducedSectionRingProduct q s i =
      evaluation (finiteReducedScheme_rationalPoint q i) s :=
  rfl

/-- Restricting to an original open gives the same field product over its actual points. -/
def actualFiniteReducedOpenSectionRingProduct (U : X.Opens) : Γ(X, U) ≃+* (U.toScheme → K) := by
  let _ : Finite ↥U.toScheme := Finite.of_injective Subtype.val Subtype.val_injective
  exact U.topIso.symm.commRingCatIsoToRingEquiv.trans
    (actualFiniteReducedSectionRingProduct (U.ι ≫ q))

end WP.AlgebraicGeometry.MarkedCurves
