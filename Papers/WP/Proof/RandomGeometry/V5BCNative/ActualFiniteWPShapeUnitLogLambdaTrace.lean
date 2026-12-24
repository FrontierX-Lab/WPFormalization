import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNUnitLambdaTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCuffPeriod

/-! Two fixed words in the original finite shape give their exact
unit-decorated physical log-lambda in all relative coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial (trace_conjugate)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The finite shape's physical log-lambda read from the signed traces of
its literal two unit peripheral words in any relative coordinate. -/
def actualFiniteShapeUnitLogLambda (s : Shape) (z : Coordinates s)
    (a b : FreeGroup (LeafIndex s)) : ℝ :=
  Real.log (Real.sqrt (actualOriginUnitLambdaSquareTrace
    (actualFiniteShapeRelativeWordSL s z a) (actualFiniteShapeRelativeWordSL s z b)))

/-- Common base-deck translation of both endpoints leaves the same trace
readout at every relative coordinate. -/
theorem actual_finite_shape_unit_log_lambda_conj (s : Shape) (z : Coordinates s)
    (a b c : FreeGroup (LeafIndex s)) :
    actualFiniteShapeUnitLogLambda s z (c*a*c⁻¹) (c*b*c⁻¹) =
      actualFiniteShapeUnitLogLambda s z a b := by
  unfold actualFiniteShapeUnitLogLambda actualOriginUnitLambdaSquareTrace
  let F := actualFiniteShapeRelativeWordSL s z
  have hMul (p q : FreeGroup (LeafIndex s)) : F (p*q) = F p*F q := by
    simp only [F,actualFiniteShapeRelativeWordSL,map_mul]
  have hInv (p : FreeGroup (LeafIndex s)) : F p⁻¹ = (F p)⁻¹ := by
    simp only [F,actualFiniteShapeRelativeWordSL,map_inv]
  change Real.log (Real.sqrt (2 -
    Matrix.trace (F (c*a*c⁻¹)).val * Matrix.trace (F (c*b*c⁻¹)).val *
      Matrix.trace (F (c*a*c⁻¹) * F (c*b*c⁻¹)).val / 4)) = _
  simp only [hMul,hInv,trace_conjugate]
  rw [show F c * F a * (F c)⁻¹ * (F c * F b * (F c)⁻¹) = F c * (F a*F b) * (F c)⁻¹ by group,
    trace_conjugate]

/-- Original labelled cusp readout identifies the trace formula with the
actual physical log-lambda of two named translated cusps of any shape. -/
theorem actual_finite_shape_unit_log_lambda_readout {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    (j k : Fin (s.numLeaves + 2)) (a b : FreeGroup (LeafIndex s)) :
    let u := a * actualFiniteShapePeripheralWord R.val j * a⁻¹
    let v := b * actualFiniteShapePeripheralWord R.val k * b⁻¹
    actualFiniteShapeUnitLogLambda s (bcFiniteForestLogLambdaRatios s y) u v =
      Real.log (actualOriginPhysicalLambda
        (actualFiniteShapeUnitCuspAxialRow T.val j a 1)
        (actualFiniteShapeUnitCuspAxialRow T.val k b 1)) := by
  intro u v
  let z := bcFiniteForestLogLambdaRatios s y
  let B := actualFiniteShapeRelativeWordSL s z u
  let C := actualFiniteShapeRelativeWordSL s z v
  let M := actualFiniteShapeUnitCuspAxialRow T.val j a 1
  let N := actualFiniteShapeUnitCuspAxialRow T.val k b 1
  have hM : project M * project B * (project M)⁻¹ = project (unipotent 1) := by
    simpa only [inv_one,one_mul,mul_one] using
      actual_finite_shape_unit_cusp_axial_row_normalizes hx hy R T j a 1
  have hN : project N * project C * (project N)⁻¹ = project (unipotent 1) := by
    simpa only [inv_one,one_mul,mul_one] using
      actual_finite_shape_unit_cusp_axial_row_normalizes hx hy R T k b 1
  change Real.log (Real.sqrt (actualOriginUnitLambdaSquareTrace B C)) = _
  rw [←actual_origin_unit_lambda_square_eq_trace M N B C hM hN,
    Real.sqrt_sq (show 0 ≤ actualOriginPhysicalLambda M N from abs_nonneg _)]

/-- The physical log-lambda of a pair of distinct original finite cusp
words is a genuine C¹ coordinate function in the ambient relative variables. -/
theorem actual_finite_shape_unit_log_lambda_contDiffAt (s : Shape) (z : Coordinates s)
    (a b : FreeGroup (LeafIndex s))
    (hPos : 0 < actualOriginUnitLambdaSquareTrace
      (actualFiniteShapeRelativeWordSL s z a) (actualFiniteShapeRelativeWordSL s z b)) :
    ContDiffAt ℝ 1 (fun p => actualFiniteShapeUnitLogLambda s p a b) z := by
  let A (p : Coordinates s) := actualFiniteShapeRelativeWordSL s p a
  let B (p : Coordinates s) := actualFiniteShapeRelativeWordSL s p b
  let K (p : Coordinates s) := actualOriginUnitLambdaSquareTrace (A p) (B p)
  have hK : ContDiffAt ℝ 1 K z := contDiffAt_actual_origin_unit_lambda_square_trace z A B
    (fun i j => (contDiff_actual_finite_shape_relative_word_entry s a i j).contDiffAt)
    (fun i j => (contDiff_actual_finite_shape_relative_word_entry s b i j).contDiffAt)
  exact (hK.sqrt hPos.ne').log (Real.sqrt_pos.mpr hPos).ne'

end WP.V5.Brownian.BC.FiniteForestGeometry
