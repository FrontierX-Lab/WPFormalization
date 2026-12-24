import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDescentFromConductor
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPushout
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage

/-! Affineness of an original nodal nonvanishing open descends from
its true affine normalization via the original reduced conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} [IsNoetherian X] [X.IsSeparated] [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
include q hNodal hDim e

/-- An open of an original nodal curve is affine when its inverse
image in the actual normalization is affine. -/
theorem actualNodal_open_isAffine_of_normalizationPreimage (U : X.Opens)
    (hU : IsAffineOpen (f (X := X) ⁻¹ᵁ U)) : IsAffineOpen U := by
  let _ : IsFinite (f (X := X)) := actualGenericStalkNormalization_isFinite q e
  let _ : Surjective (f (X := X)) := actualGenericStalkNormalization_surjective q e
  let a := pullback.fst (f (X := X)) (g q)
  let b := pullback.snd (f (X := X)) (g q)
  let D := (g q) ⁻¹ᵁ U
  let _ : Finite ↥(actualNodalSingularScheme q) := actualNodalSingularScheme_finite q hNodal hDim
  let _ : Finite ↥D.toScheme := Finite.of_injective Subtype.val Subtype.val_injective
  have hD : IsAffineOpen D := actualFiniteReducedScheme_isAffine (D.ι ≫ g q ≫ q)
  exact actualConductor_isAffineOpen_of_affinePreimages q (f (X := X)) (g q) a b
    pullback.condition (actualNodalNormalizedConductor_sectionPullback q hNodal) U hU hD

/-- For the actual original framed power, the affine normalized
nonvanishing open gives an affine original nonvanishing open. -/
theorem actualNodalLinePowerSection_nonvanishing_isAffine_of_normalization
    {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    {d : ℕ} (s : actualZariskiLinePowerSections O u d)
    (hs : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing
      (fun i => f (X := X) ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u (f (X := X)))
      (actualZariskiLinePowerSections_pullback O u (f (X := X)) d s))) :
    IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s) := by
  apply actualNodal_open_isAffine_of_normalizationPreimage q hNodal hDim e
  rwa [actualZariskiLinePowerSections_nonvanishing_pullback] at hs

end WP.AlgebraicGeometry.MarkedCurves
