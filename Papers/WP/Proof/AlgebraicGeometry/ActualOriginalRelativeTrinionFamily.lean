import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroTrinionFieldClassification
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedClosedCoverDescent
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! The actual standard projective line and its three original ordered
sections are a stable family over every complex base, by base change
from the classified genuine family over the ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (y : S ⟶ Spec (CommRingCat.of ℂ))

private theorem absoluteTrinionMark_ground (i : Fin 3) :
    specialPoint ℂ i ≫ lineStructureMorphism ℂ = 𝟙 _ := by
  let a := (actualGenusZeroTrinionOverField_markedIso_unique ℂ
    (complexTrinionRationalStableFamily (𝟙 _))).default
  rw [← a.marks i, Category.assoc, a.hom_over]
  exact (complexTrinionRationalStableFamily (𝟙 _)).prestable.section_eq i

/-- The original stable complex trinion is canonically the original
marked relative projective line, over every complex base scheme. -/
def complexTrinionOriginalRelativeLineIso :
    MarkedFamilyIso (complexTrinionStableFamily y).prestable.projection
      (pullback.snd (lineStructureMorphism ℂ) y) (complexTrinionStableFamily y).prestable.marks
      (originalRelativeMark ℂ y) := by
  let F := complexTrinionRationalStableFamily (𝟙 (Spec (CommRingCat.of ℂ)))
  let a := (actualGenusZeroTrinionOverField_markedIso_unique ℂ F).default
  let b := (complexTrinionStableFamilyFromPoint y).inv
  exact b.trans (a.cartesian y F.prestable.section_eq absoluteTrinionMark_ground)

/-- The actual pullback of the original projective line, with the actual
standard sections, is a stable marked family over any complex base. -/
def originalRelativeTrinionStableFamily : StableMarkedCurveFamily S 0 3 :=
  stableMarkedCurveFamilyOfMarkedIso (complexTrinionStableFamily y)
    (pullback.snd (lineStructureMorphism ℂ) y) (originalRelativeMark ℂ y)
    (complexTrinionOriginalRelativeLineIso y)

/-- The actual canonical relative family also satisfies component
stability over all fields of definition of its geometric fibres. -/
def originalRelativeTrinionRationalStableFamily : PointedRationalStableFamily S 3 where
  prestable := (originalRelativeTrinionStableFamily y).prestable
  componentStable K _ z := by
    let F := complexTrinionRationalStableFamily y
    let G := originalRelativeTrinionStableFamily y
    let a := (complexTrinionOriginalRelativeLineIso y).cartesian z F.prestable.section_eq
      G.prestable.section_eq
    exact rationalComponentStable_transport K a.iso _ _ a.marks _ _ a.hom_over
      (F.componentStable K z)

end WP.AlgebraicGeometry.MarkedCurves
