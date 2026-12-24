import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSmoothDivisor
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The first Chern integral across a transverse zero in a smooth complex coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


theorem partial_integral {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : ℂ) :
    Integrable (fun z => fderiv ℝ f z v) ∧ (∫ z, fderiv ℝ f z v) = 0 := by
  have hi : Integrable (fun z => fderiv ℝ f z v) := ((hf.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  refine ⟨hi,?_⟩
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi)
    (by simp only [one_mul]; exact hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa using he

theorem compact_stokes {a : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    Integrable (fun z => extDeriv a z ![1,Complex.I]) ∧
      (∫ z, extDeriv a z ![1,Complex.I]) = 0 := by
  let c (i : Fin 2) :=
    ContinuousAlternatingMap.apply ℝ ℂ ℝ (i.removeNth ![(1 : ℂ),Complex.I])
  have h (i : Fin 2) (v : ℂ) := partial_integral
    ((c i).contDiff.comp ha) (hc.comp_left (map_zero (c i))) v
  have he : (fun z => extDeriv a z ![1,Complex.I]) =
      fun z => fderiv ℝ (c 0 ∘ a) z 1 - fderiv ℝ (c 1 ∘ a) z Complex.I := by
    funext z
    rw [extDeriv_apply (ha.differentiable (by simp) z),Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,sub_eq_add_neg]
    rfl
  rw [he]
  obtain ⟨hi,hi'⟩ := h 0 1
  obtain ⟨hj,hj'⟩ := h 1 Complex.I
  exact ⟨hi.sub hj,by rw [integral_sub hi hj,hi',hj',sub_zero]⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
