import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeWordRegularity
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Physical axial lengths of the common marked words are regular
readouts in the original finite log-lambda coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot

/-- The original axial word trace in the common finite relative chart. -/
def actualFiniteShapeRelativeAbsTrace (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) : ℝ :=
  |Matrix.trace (actualFiniteShapeRelativeWordSL s z w).val|

/-- The physical closed-geodesic length of that original marked word. -/
def actualFiniteShapeRelativeLength (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) : ℝ :=
  2 * Real.arcosh (actualFiniteShapeRelativeAbsTrace s z w / 2)

theorem actual_finite_shape_relative_absTrace_contDiffAt (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) (hz : 2 < actualFiniteShapeRelativeAbsTrace s z w) :
    ContDiffAt ℝ 1 (fun x => actualFiniteShapeRelativeAbsTrace s x w) z := by
  let f (x : Coordinates s) := Matrix.trace (actualFiniteShapeRelativeWordSL s x w).val
  have hF : ContDiff ℝ 1 f := by
    simp only [f,Matrix.trace_fin_two]
    exact (contDiff_actual_finite_shape_relative_word_entry s w 0 0).add
      (contDiff_actual_finite_shape_relative_word_entry s w 1 1)
  have hNe : f z ≠ 0 := by
    intro h
    change 2 < |f z| at hz
    rw [h,abs_zero] at hz
    norm_num at hz
  exact (contDiffAt_abs hNe).comp z hF.contDiffAt

theorem actual_finite_shape_relative_length_contDiffAt (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) (hz : 2 < actualFiniteShapeRelativeAbsTrace s z w) :
    ContDiffAt ℝ 1 (fun x => actualFiniteShapeRelativeLength s x w) z := by
  let f (x : Coordinates s) := actualFiniteShapeRelativeAbsTrace s x w / 2
  have hD : f z ∈ Set.Ioi (1 : ℝ) := by
    change 1 < actualFiniteShapeRelativeAbsTrace s z w / 2
    linarith only [hz]
  have hF : ContDiffAt ℝ 1 f z :=
    (actual_finite_shape_relative_absTrace_contDiffAt s z w hz).div_const 2
  have hArcosh : ContDiffAt ℝ 1 (Real.arcosh ∘ f) z := (Real.contDiffAt_arcosh hD).comp z hF
  change ContDiffAt ℝ 1 (fun x => 2 * (Real.arcosh ∘ f) x) z
  exact contDiffAt_const.mul hArcosh

/-- The full finite relative coordinates read the length and the axial
trace threshold of the literal same-family marked word. -/
theorem actual_finite_common_shape_relative_length_readout {s : Shape} (x y : Coordinates s)
    (hy : StrictAdmissible 0 s y) (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩)
    (w : FreeGroup (LeafIndex s))
    (hAx : IsAxial ((actualFiniteCommonShapeRepresentation x y R S).hom
      (actualFiniteShapeWordEquiv x R w))) :
    let z := bcFiniteForestLogLambdaRatios s y
    let a := (actualFiniteCommonShapeRepresentation x y R S).hom (actualFiniteShapeWordEquiv x R w)
    2 < actualFiniteShapeRelativeAbsTrace s z w ∧
      actualFiniteShapeRelativeLength s z w = physicalLength a ∧
      actualFiniteShapeRelativeAbsTrace s z w = 2 * Real.cosh (physicalLength a / 2) := by
  intro z a
  let A := actualFiniteShapeRelativeWordSL s z w
  have hP : project A = (actualFiniteCommonShapeRepresentation x y R S).hom
      (actualFiniteShapeWordEquiv x R w) := by
    rw [actual_finite_common_shape_representation_word]
    exact actual_finite_shape_relative_word_projects s y hy S w
  have hAx' : IsAxial (QuotientGroup.mk A : PSL2) := by
    change IsAxial (project A)
    rw [hP]
    exact hAx
  have hA := (isAxial_mk_iff A).mp hAx'
  have hPa : project A = a := hP
  refine ⟨hA,?_,?_⟩
  · rw [←hPa]
    change 2 * Real.arcosh (|Matrix.trace A.val| / 2) = translationLength A
    exact (translationLength_eq_arcosh A hA).symm
  · rw [←hPa]
    exact abs_trace_eq_cosh_translationLength A hA

end WP.V5.Brownian.BC.FiniteForestGeometry
