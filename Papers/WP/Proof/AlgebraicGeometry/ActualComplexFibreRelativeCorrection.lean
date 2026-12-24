import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativePartition

/-! Subtracting the Hessian of a potential from a closed (1,1)-form is
compatible with all the changes of fibre coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} {C : Cover ι J x}

namespace Curvature

variable (hJ : ∀ u, J (J u) = -u) (A : Curvature C) (f : Field C)

include hJ in
theorem closed_sub (i : ι) :
    Closed (product J) (coefficients (A.form i) - hessian (product J) (f.val i)) :=
  (A.closed i).sub (hessian_closed (product_neg hJ) (f.smooth i))

def correction : Curvature C where
  form i := A.form i - extDeriv (dc (prodJ J) (f.val i))
  closed i := by
    change Closed (product J)
      (coefficients (A.form i) - coefficients (extDeriv (dc (prodJ J) (f.val i))))
    rw [read_hessian (prodJ J) (f.smooth i)]
    exact closed_sub hJ A f i
  agree i j z hz r s := by
    have he := pull (f.agree i j z hz) (f.smooth i) (f.smooth j)
      ((C.change i j).smooth z hz) ((C.change i j).linear z hz) r s
    rw [← read_hessian (prodJ J) (f.smooth i), ← read_hessian (prodJ J) (f.smooth j)] at he
    exact congrArg₂ (· - ·) (A.agree i j z hz r s) he

theorem correction_eq (i : ι) :
    coefficients ((correction hJ A f).form i) =
      coefficients (A.form i) - hessian (product J) (f.val i) := by
  have he : coefficients (extDeriv (dc (prodJ J) (f.val i))) =
      hessian (product J) (f.val i) := read_hessian _ (f.smooth i)
  rw [← he]
  rfl

end Curvature

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
