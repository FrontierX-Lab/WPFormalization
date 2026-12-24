import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeProjection

/-! Bilinear combination of two projected terms. -/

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

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E}

namespace Cover

variable (C : Cover ι J x) (f : Field C) (A : Curvature C) (u v : E)

theorem value_diff (y : E) : DifferentiableAt ℝ (C.value f A) y :=
  DifferentiableAt.sum fun i _ => differentiable (C.term_test f A i) y

theorem value_dir_diff (y w : E) : DifferentiableAt ℝ (dir w (C.value f A)) y := by
  rw [value, dir_sum (fun i => differentiable (C.term_test f A i))]
  exact DifferentiableAt.sum fun i _ => dir_differentiable (C.term_test f A i) y w

theorem add_value (g : Field C) (B : Curvature C) :
    hessian J (C.value f A + C.value g B) u v x =
      hessian J (C.value f A) u v x + hessian J (C.value g B) u v x := by
  let H : Fin 2 → E → ℝ := ![C.value f A, C.value g B]
  have hd (i : Fin 2) (y : E) : DifferentiableAt ℝ (H i) y := by
    fin_cases i
    · exact C.value_diff f A y
    · exact C.value_diff g B y
  have ht (i : Fin 2) (y w : E) : DifferentiableAt ℝ (dir w (H i)) y := by
    fin_cases i
    · exact C.value_dir_diff f A y w
    · exact C.value_dir_diff g B y w
  simpa [H, Fin.sum_univ_two] using hessian_sum J hd ht u v x

theorem wedge_int (i : ι) : Integrable fun z =>
    C.weight i i (x, z) * wedge J (f.val i) (A.form i) u v (x, z) := by
  have hw := Relative.smooth u v (f.smooth i) (A.closed i)
  exact integrable x ((C.smooth i i).mul hw).continuous (C.compact i).mul_right

theorem combined (g : Field C) (B : Curvature C) :
    hessian J (C.value f A + C.value g B) u v x =
      ∑ i, ∫ z, C.weight i i (x, z) * (wedge J (f.val i) (A.form i) u v (x, z) +
        wedge J (g.val i) (B.form i) u v (x, z)) := by
  rw [C.add_value f A u v g B, project, project, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_add (C.wedge_int f A u v i) (C.wedge_int g B u v i)]
  simp only [mul_add]

end Cover

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
