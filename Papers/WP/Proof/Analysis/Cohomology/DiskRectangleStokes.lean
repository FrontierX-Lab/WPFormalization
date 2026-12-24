import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

noncomputable section
namespace WP.Geometry.DiskStokes
open MeasureTheory
open scoped Interval

abbrev Plane := ℝ × ℝ

def component (a : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ) (v : Plane) (x : Plane) : ℂ :=
  a x (fun _ => v)

theorem component_differentiable {a : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : Differentiable ℝ a) (v : Plane) : Differentiable ℝ (component a v) :=
  (ContinuousAlternatingMap.apply ℝ Plane ℂ (fun _ : Fin 1 => v)).differentiable.comp ha

theorem extDeriv_plane_basis {a : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : Differentiable ℝ a) (x : Plane) :
    extDeriv a x ![(1, 0), (0, 1)] =
      fderiv ℝ (component a (0, 1)) x (1, 0) -
      fderiv ℝ (component a (1, 0)) x (0, 1) := by
  rw [extDeriv_apply (ha x), Fin.sum_univ_two]
  have h0 : (fun y => a y ((0 : Fin 2).removeNth ![(1, 0), (0, 1)])) =
      component a (0, 1) := by
    funext y
    apply congrArg (a y)
    funext k
    fin_cases k
    rfl
  have h1 : (fun y => a y ((1 : Fin 2).removeNth ![(1, 0), (0, 1)])) =
      component a (1, 0) := by
    funext y
    apply congrArg (a y)
    funext k
    fin_cases k
    rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

/-- Stokes on a real rectangle for the actual alternating one-form and exterior derivative. -/
theorem rectangle_stokes {a : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : Differentiable ℝ a)
    (hd : Continuous (fun x => extDeriv a x ![(1, 0), (0, 1)]))
    (r₀ r₁ t₀ t₁ : ℝ) :
    (∫ r in r₀..r₁, ∫ t in t₀..t₁, extDeriv a (r,t) ![(1,0),(0,1)]) =
      (((∫ r in r₀..r₁, -component a (1,0) (r,t₁)) -
        ∫ r in r₀..r₁, -component a (1,0) (r,t₀)) +
        ∫ t in t₀..t₁, component a (0,1) (r₁,t)) -
        ∫ t in t₀..t₁, component a (0,1) (r₀,t) := by
  have hf := component_differentiable ha (0,1)
  have hg := component_differentiable ha (1,0)
  have he : (fun x => fderiv ℝ (component a (0,1)) x (1,0) +
      (-fderiv ℝ (component a (1,0)) x) (0,1)) =
      (fun x => extDeriv a x ![(1,0),(0,1)]) := by
    funext x
    rw [extDeriv_plane_basis ha]
    simp [sub_eq_add_neg]
  have h := integral2_divergence_prod_of_hasFDerivAt
    (component a (0,1)) (fun x => -component a (1,0) x)
    (fderiv ℝ (component a (0,1))) (fun x => -fderiv ℝ (component a (1,0)) x)
    r₀ t₀ r₁ t₁ hf.continuous.continuousOn hg.continuous.neg.continuousOn
    (fun x _ => (hf x).hasFDerivAt) (fun x _ => (hg x).hasFDerivAt.neg) ?_
  · simpa only [neg_apply, ← sub_eq_add_neg,
      ← extDeriv_plane_basis ha] using h
  · rw [he]
    exact hd.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
end WP.Geometry.DiskStokes
