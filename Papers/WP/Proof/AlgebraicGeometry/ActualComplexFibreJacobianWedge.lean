import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreJacobian
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMoments

/-! Evaluate the oriented wedge after moving a horizontal test covector back through
a local inverse to a fixed projection. Absolute values occur only in the volume measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n p q : ℕ}

private theorem top_basis (h : n = p) (b : Module.Basis (Fin p) ℝ E)
    (β : OpenSmoothChartArrows.ModelForm E n) (L : E →L[ℝ] E) :
    (β.compContinuousLinearMap L) (fun i => b (Fin.cast h i)) =
      L.det * β (fun i => b (Fin.cast h i)) := by
  subst n
  exact realTopForm_comp_basis b β L

theorem horizontal_wedge (h : p + q = n) (b : Module.Basis (Fin n) ℝ E)
    (L : E →L[ℝ] E) (D T : E →L[ℝ] H) (hD : D.comp L = T)
    (β : OpenSmoothChartArrows.ModelForm E p) (α : OpenSmoothChartArrows.ModelForm H q) :
    actualRealContinuousWedge p q (β.compContinuousLinearMap L)
        (α.compContinuousLinearMap T) (fun i => b (Fin.cast h i)) =
    L.det * actualRealContinuousWedge p q β
        (α.compContinuousLinearMap D) (fun i => b (Fin.cast h i)) := by
  subst T
  have he : α.compContinuousLinearMap (D.comp L) =
      (α.compContinuousLinearMap D).compContinuousLinearMap L := rfl
  rw [he, actualRealContinuousWedge_compContinuousLinearMap, top_basis]

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
