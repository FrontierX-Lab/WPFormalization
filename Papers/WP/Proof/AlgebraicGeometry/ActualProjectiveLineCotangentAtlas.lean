import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAtlasChoice
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity
import Papers.WP.Proof.Geometry.Node.ScalarFibreRelativeDimension
import Mathlib.RingTheory.Kaehler.Polynomial

/-! The actual canonical atlas of the original projective line admits its
two original polynomial differential frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ScalarFibreGeometry
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

variable (K : Type) [Field K]

private abbrev X := projectiveLine K
private abbrev q := lineStructureMorphism K
private abbrev f (b : Bool) := linePolynomialChart K b

private def selected (b : Bool) : X K :=
  f K b ⟨⊥, inferInstance⟩

private def polynomialCanonicalLine : ActualRelativeAffineCanonicalLine K (Polynomial K) :=
  .smooth (polynomialGround_relativeDimension_one K)

/-- On the original polynomial chart, the affine canonical line is its
genuine differential module framed by the derivative of its coordinate. -/
def actualProjectiveLineCotangentChart (b : Bool) :
    ActualRelativeCanonicalModuleFrame (q K) (selected K b) where
  ring := CommRingCat.of (Polynomial K)
  ground := inferInstance
  toOriginal := f K b
  openImmersion := inferInstance
  point := ⟨⟨⊥, inferInstance⟩, rfl⟩
  projection_eq := linePolynomialChart_ground K b
  line := polynomialCanonicalLine K
  frame := (KaehlerDifferential.polynomialEquiv K).symm

/-- The normalized generator is the actual differential of the original
polynomial coordinate on this chart. -/
theorem actualProjectiveLineCotangentChart_frame_one (b : Bool) :
    (actualProjectiveLineCotangentChart K b).frame 1 =
      (show (polynomialCanonicalLine K).coefficientModule from
        KaehlerDifferential.D K (Polynomial K) Polynomial.X) := by
  change (KaehlerDifferential.polynomialEquiv K).symm 1 = _
  rw [KaehlerDifferential.polynomialEquiv_symm, one_smul]

private theorem lineSeparated : (X K).IsSeparated := by
  let := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  refine ⟨?_⟩
  rw [← terminal.comp_from (q K)]
  infer_instance

/-- Every actual covering canonical atlas yields the same line as the
two original polynomial differential frames. -/
def actualProjectiveLineCanonicalAtlasIso
    (F : ∀ x : X K, ActualRelativeCanonicalModuleFrame (q K) x) :
    letI := lineSeparated K
    actualCanonicalModuleAtlasLine F ≅
      actualCanonicalModuleIndexedLine (actualProjectiveLineCotangentChart K) := by
  letI := lineSeparated K
  have hF : (⨆ x, (F x).originalOpen) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (F x).originalOpen_mem⟩
  exact actualCanonicalModuleIndexedLine_choiceIso F (actualProjectiveLineCotangentChart K)
    hF ((lineTwoChartCover K).iSup_opensRange)

end WP.AlgebraicGeometry.ProjectiveH1
