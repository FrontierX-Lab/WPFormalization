import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineTwoEndpointCanonicalTwist
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneEndomorphismUnit

/-! Two true reduced endpoints trivialize the actual logarithmic line of the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private abbrev P := projectiveLine K

local instance : (P K).IsSeparated := by
  let := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  constructor
  rw [← terminal.comp_from (lineStructureMorphism K)]
  infer_instance

/-- The true Hom twist by the original reduced endpoint divisor is
the actual structure sheaf, for any choice of true canonical frames. -/
def actualProjectiveLineTwoEndpointLogarithmicUnitIso
    {D : Scheme.{0}} [IsReduced D] (d : D ⟶ P K) [IsClosedImmersion d]
    (hD : Set.range d = Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K))
    (F : ∀ x : P K, ActualRelativeCanonicalModuleFrame (lineStructureMorphism K) x) :
    homSheaf (P K) (ideal d) (actualCanonicalModuleAtlasLine F) ≅ unit (P K) := by
  let O (b : Bool) := (actualProjectiveLineCotangentChart K b).originalOpen
  have hO : iSup O = ⊤ := (lineTwoChartCover K).iSup_opensRange
  let E := actualProjectiveLineTwoEndpointIdealCanonicalIso K d hD ≪≫
    (actualProjectiveLineCanonicalAtlasIso K F).symm
  exact homIso (P K) (Iso.refl (ideal d)) E.symm ≪≫
    actualRankOneEndomorphismUnitIso (ideal d) O hO
      (actualProjectiveLineTwoEndpointIdealFrame K d hD)

end WP.AlgebraicGeometry.MarkedCurves
