import Papers.WP.Proof.AlgebraicGeometry.ActualNodalTwoAttachmentSectionPinch
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedTwoAttachmentCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedOpenResidueNaturality

/-! On the actual exceptional chart the restriction from the two node residues to
its original four conductor branches duplicates each residue at its two branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsReduced X] [IsNoetherian X]
    (U : X.Opens)

private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualNodalSingularι q
private abbrev a := pullback.fst (ν (X := X)) (i q)
private abbrev b := pullback.snd (ν (X := X)) (i q)
private abbrev qB := (a q ≫ ν (X := X)) ≫ q
private abbrev qD := i q ≫ q
private abbrev V := (a q ≫ ν (X := X)) ⁻¹ᵁ U
private abbrev W := (i q) ⁻¹ᵁ U

private theorem le_pullback : V q U ≤ (b q) ⁻¹ᵁ W q U := by
  change (a q ≫ ν (X := X)) ⁻¹ᵁ U ≤ _
  rw [pullback.condition]
  exact le_rfl

private theorem branch_projection_ground : b q ≫ qD q = qB q := by
  rw [← Category.assoc, ← pullback.condition]

variable [IsAlgClosed K] [Finite ↥(actualNodalNormalizedConductor q)]
    [Finite ↥(actualNodalSingularScheme q)]
    [IsReduced (actualNodalNormalizedConductor q)] [IsReduced (actualNodalSingularScheme q)]
    [LocallyOfFiniteType (qB q)] [LocallyOfFiniteType (qD q)]
    (eD : Fin 2 ≃ (W q U).toScheme) (eB : Fin 2 × Fin 2 ≃ (V q U).toScheme)
    (h : ∀ j k : Fin 2, (b q).resLE (W q U) (V q U) (le_pullback q U) (eB (j, k)) = eD j)

private abbrev d := actualFiniteReducedOpenTwoPoints (qD q) (W q U) eD
private abbrev c := actualFiniteReducedOpenFourBranches (qB q) (V q U) eB

include h in
/-- In the actual four ordered coordinates, restriction of a node section is the literal
pair of original diagonal residue maps. -/
theorem actualNodalConductorResidueCoordinates_diagonal
    (r : Γ(actualNodalSingularScheme q, W q U)) :
    c q U eB ((b q).appLE (W q U) (V q U) (le_pullback q U) r) =
      (((d q U eD r).1, (d q U eD r).1), ((d q U eD r).2, (d q U eD r).2)) := by
  have hAt (j k : Fin 2) := actualFiniteReducedOpenSectionRingProduct_appLE_of_finite
    (qB q) (qD q) (b q) (le_pullback q U) (branch_projection_ground q) (eB (j, k)) r
  have H (j k : Fin 2) :
      actualFiniteReducedOpenSectionRingProduct (qB q) (V q U)
        ((b q).appLE (W q U) (V q U) (le_pullback q U) r) (eB (j, k)) =
      actualFiniteReducedOpenSectionRingProduct (qD q) (W q U) r (eD j) := by
    rw [← h j k]
    exact hAt j k
  rw [c, d, actualFiniteReducedOpenFourBranches_apply, actualFiniteReducedOpenTwoPoints_apply]
  exact Prod.ext (Prod.ext (H 0 0) (H 0 1)) (Prod.ext (H 1 0) (H 1 1))

end WP.AlgebraicGeometry.MarkedCurves
