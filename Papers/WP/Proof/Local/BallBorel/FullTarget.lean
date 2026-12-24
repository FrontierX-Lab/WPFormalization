import Papers.WP.Proof.Local.BallBorel.PrimitiveInputs

/-! The complete source goal, kept distinct from the proved general generated-
group extension. No inhabitant or reconstruction hypothesis is supplied. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal Classical
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Factorial WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

/-- The original appT:99--105 assertion. The extension must be the actual
generated-subgroup ball evaluation on its good locus and zero elsewhere.
Existence of the primitive input and agreement with the original ambient
quotient ball are conclusions, for every discrete torsion-free PSL group.
The limit groups are not restricted to finite area. -/
def RootedBallBorelTarget (C : QuotientClassicalGeometry) : Prop :=
  ∀ (r : ℝ≥0) (F : CompactGHP → ℝ), Measurable F →
    (∃ M : ℝ, ∀ b, |F b| ≤ M) →
    ∃ E : Configuration PSL2 → ℝ, Measurable E ∧
      (∃ M : ℝ, ∀ q, |E q| ≤ M) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ b, |F b| ≤ M) → ∀ q, |E q| ≤ M) ∧
      (∀ q : GoodConfiguration, E q.val = F (quotientBall C (generatedSurface q) r)) ∧
      (∀ q, ¬ValidGenerated q → E q = 0) ∧
      ∀ Gamma : SurfaceGroup,
        ∃ hfin : (primitiveWindow Gamma.val.group (4 * (r : ℝ) + 1)).Finite,
          E (primitiveConfiguration Gamma (4 * (r : ℝ) + 1) hfin) =
            F (quotientBall C Gamma r)

end WP.V5.Local.BallBorel
