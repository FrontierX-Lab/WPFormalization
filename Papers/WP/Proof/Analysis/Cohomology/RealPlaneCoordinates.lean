import Papers.WP.Proof.Analysis.Cohomology.PlanePrimitive
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Exact conversion between the actual complex coordinate plane and ℝ²,
including the orientation of its one-form coefficients and the genuine measure. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open SmoothForms ProjectiveWedge ProjectivePoincare ContinuousAlternatingMap MeasureTheory
open scoped ContDiff

 def coordinateOneForm (P Q : ℝ × ℝ → ℂ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) :
    smoothForms ℂ ℂ 1 :=
  ⟨fun z => P (Complex.equivRealProdCLM z) • realCoordinateForm +
    Q (Complex.equivRealProdCLM z) • imagCoordinateForm,
    ((hP.comp Complex.equivRealProdCLM.contDiff).smul contDiff_const).add
      ((hQ.comp Complex.equivRealProdCLM.contDiff).smul contDiff_const)⟩

 theorem coordinateOneForm_apply (P Q : ℝ × ℝ → ℂ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (z : ℂ) (v : Fin 1 → ℂ) :
    (coordinateOneForm P Q hP hQ).val z v =
      P (Complex.equivRealProdCLM z) * (v 0).re + Q (Complex.equivRealProdCLM z) * (v 0).im := rfl

 theorem coordinateOneForm_one (P Q : ℝ × ℝ → ℂ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (z : ℂ) : (coordinateOneForm P Q hP hQ).val z (fun _ => 1) = P (Complex.equivRealProdCLM z) := by
  rw [coordinateOneForm_apply]
  simp

 theorem coordinateOneForm_I (P Q : ℝ × ℝ → ℂ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (z : ℂ) : (coordinateOneForm P Q hP hQ).val z (fun _ => Complex.I) = Q (Complex.equivRealProdCLM z) := by
  rw [coordinateOneForm_apply]
  simp

 theorem coordinateOneForm_compact (P Q : ℝ × ℝ → ℂ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hcP : HasCompactSupport P) (hcQ : HasCompactSupport Q) :
    HasCompactSupport (coordinateOneForm P Q hP hQ).val :=
  (hcP.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph).smul_right.add
    (hcQ.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph).smul_right

 theorem coordinateOneForm_differential (P Q : ℝ × ℝ → ℂ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (z : ℂ) :
    (differential ℂ ℂ 1 (coordinateOneForm P Q hP hQ)).val z ![1, Complex.I] =
      fderiv ℝ Q (Complex.equivRealProdCLM z) (1, 0) -
      fderiv ℝ P (Complex.equivRealProdCLM z) (0, 1) := by
  rw [differential_one_apply]
  change fderiv ℝ (fun x => (coordinateOneForm P Q hP hQ).val x (fun _ => Complex.I)) z 1 -
    fderiv ℝ (fun x => (coordinateOneForm P Q hP hQ).val x (fun _ => 1)) z Complex.I = _
  simp_rw [coordinateOneForm_I, coordinateOneForm_one]
  rw [fderiv_fun_comp z (hQ.differentiable (by simp)).differentiableAt Complex.equivRealProdCLM.differentiableAt,
    fderiv_fun_comp z (hP.differentiable (by simp)).differentiableAt Complex.equivRealProdCLM.differentiableAt,
    Complex.equivRealProdCLM.fderiv]
  rfl

 theorem integral_realCoordinates (q : ℂ → ℂ) :
    (∫ p : ℝ × ℝ, q (Complex.equivRealProdCLM.symm p)) = ∫ z : ℂ, q z := by
  exact Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
    (g := q)

end WP.Geometry.ProjectiveH2Construction
