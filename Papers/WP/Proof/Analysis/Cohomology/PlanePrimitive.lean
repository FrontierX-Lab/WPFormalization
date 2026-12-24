import Papers.WP.Proof.Analysis.Cohomology.Leibniz
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Actual smooth primitives of closed one-forms on the coordinate plane,
using Mathlib's proved path-integral Poincare lemma. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectivePoincare
open SmoothForms ProjectiveWedge ContinuousAlternatingMap Set
open scoped ContDiff

 def linearOne (a : smoothForms ℂ ℂ 1) (z : ℂ) : ℂ →L[ℝ] ℂ := oneAsLinear (a.val z)

 theorem linearOne_smooth (a : smoothForms ℂ ℂ 1) : ContDiff ℝ ∞ (linearOne a) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.contDiff.comp
    (smooth ℂ ℂ a)

 theorem coefficient_fderiv (a : smoothForms ℂ ℂ 1) (z u v : ℂ) :
    fderiv ℝ (fun x => a.val x (fun _ => v)) z u = fderiv ℝ (linearOne a) z u v := by
  change fderiv ℝ (fun x => linearOne a x v) z u = _
  rw [fderiv_clm_apply ((linearOne_smooth a).differentiable (by simp)).differentiableAt
    (differentiableAt_const (c := v))]
  simp

 theorem closed_one_symmetric (a : smoothForms ℂ ℂ 1) (ha : differential ℂ ℂ 1 a = 0)
    (z u v : ℂ) : fderiv ℝ (linearOne a) z u v = fderiv ℝ (linearOne a) z v u := by
  have hh := congrArg (fun w : smoothForms ℂ ℂ 2 => w.val z ![u, v]) ha
  rw [differential_one_apply] at hh
  change fderiv ℝ (fun x => a.val x (fun _ => v)) z u -
    fderiv ℝ (fun x => a.val x (fun _ => u)) z v = 0 at hh
  rw [coefficient_fderiv, coefficient_fderiv] at hh
  exact sub_eq_zero.mp hh

/-- The primitive is supplied by the actual path-integral theorem, then its
actual derivative upgrades it to C∞ regularity. -/
 theorem exists_smooth_primitive_function (a : smoothForms ℂ ℂ 1)
    (ha : differential ℂ ℂ 1 a = 0) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ ∀ z, HasFDerivAt f (linearOne a z) z := by
  obtain ⟨f, hf⟩ := (convex_univ : Convex ℝ (univ : Set ℂ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ ((linearOne_smooth a).differentiable (by simp)).differentiableOn
    (fun z _ u v => closed_one_symmetric a ha z u v)
  have hd : Differentiable ℝ f := fun z => (hf z (mem_univ z)).differentiableAt
  have he : fderiv ℝ f = linearOne a := funext fun z => (hf z (mem_univ z)).fderiv
  refine ⟨f, contDiff_infty_iff_fderiv.mpr ⟨hd, ?_⟩, fun z => hf z (mem_univ z)⟩
  rw [he]
  exact linearOne_smooth a

 def functionForm (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) : smoothForms ℂ ℂ 0 :=
  ⟨fun z => constOfIsEmpty ℝ ℂ (Fin 0) (f z),
    (constOfIsEmptyLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (ι := Fin 0)).toContinuousLinearEquiv.contDiff.comp hf⟩

@[simp] theorem scalarCoefficient_functionForm (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) :
    scalarCoefficient (functionForm f hf) = f := rfl

/-- Closed actual smooth one-forms on the plane have actual smooth zero-form primitives. -/
 theorem plane_one_exact (a : smoothForms ℂ ℂ 1) (ha : differential ℂ ℂ 1 a = 0) :
    ∃ f : smoothForms ℂ ℂ 0, differential ℂ ℂ 0 f = a := by
  obtain ⟨f, hf, hd⟩ := exists_smooth_primitive_function a ha
  refine ⟨functionForm f hf, ?_⟩
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rw [differential_zero_apply, scalarCoefficient_functionForm, (hd z).fderiv]
  change a.val z (fun _ => v 0) = a.val z v
  congr 1
  funext k
  fin_cases k
  rfl

end WP.Geometry.ProjectivePoincare
