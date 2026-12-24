import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole
import Papers.WP.Proof.Geometry.ActualCollarGeometry.PhysicalCurvature
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledCurvature
open WP.V5.Geometry.ConformalNormal Set Filter
open scoped _root_.Topology ContDiff

/-- The normal interface's 1/I derivatives are exactly the standard real
Laplacian. No sign or factor is a curvature convention here. -/
lemma euclideanLaplacian_eq (f : ℂ→ℝ) (z : ℂ) (hf : ContDiffAt ℝ 2 f z) :
    euclideanLaplacian f z = Laplacian.laplacian f z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold euclideanLaplacian
  rw [fderiv_clm_apply hd (differentiableAt_const (1:ℂ)),fderiv_clm_apply hd (differentiableAt_const Complex.I)]
  simp

/-- The actual two-coordinate chain rule, retaining the full second
Frechet derivative before conformal cancellation. -/
lemma directional_second_comp (f : ℂ→ℝ) (g : ℂ→ℂ) (z v : ℂ)
    (hf : ContDiffAt ℝ 2 f (g z)) (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (fun w => fderiv ℝ (f ∘ g) w v) z v =
      (fderiv ℝ f (g z)) (fderiv ℝ (fun w => fderiv ℝ g w v) z v) +
        (fderiv ℝ (fderiv ℝ f) (g z)) (fderiv ℝ g z v) (fderiv ℝ g z v) := by
  have hgd := hg.differentiableAt (by norm_num)
  have hff : DifferentiableAt ℝ (fderiv ℝ f) (g z) :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hgg : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hgerm : (fun w => fderiv ℝ (f ∘ g) w v) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ f (g w) (fderiv ℝ g w v)) := by
    have hfN := hf.eventually (by norm_num)
    have hgN := hg.eventually (by norm_num)
    filter_upwards [hgd.continuousAt.eventually hfN,hgN] with w hfw hgw
    rw [fderiv_comp w (hfw.differentiableAt (by norm_num)) (hgw.differentiableAt (by norm_num))]
    rfl
  have hA : DifferentiableAt ℝ (fun w => fderiv ℝ f (g w)) z := hff.comp z hgd
  have hcomp : fderiv ℝ (fun w => fderiv ℝ f (g w)) z =
      (fderiv ℝ (fderiv ℝ f) (g z)).comp (fderiv ℝ g z) := fderiv_comp z hff hgd
  rw [hgerm.fderiv_eq,fderiv_clm_apply hA
    (hgg.clm_apply (differentiableAt_const v)),hcomp]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

/-- A real bilinear form has conformally scaled trace, with BOTH mixed
terms cancelling and no symmetry assumption. -/
lemma conformal_bilinear_trace (B : ℂ→L[ℝ]ℂ→L[ℝ]ℝ) (a : ℂ) :
    B a a + B (Complex.I*a) (Complex.I*a) = ‖a‖^2*(B 1 1+B Complex.I Complex.I) := by
  have ha : a = a.re • (1:ℂ)+a.im • Complex.I := by apply Complex.ext <;> simp
  have hi : Complex.I*a = (-a.im) • (1:ℂ)+a.re • Complex.I := by apply Complex.ext <;> simp
  conv_lhs =>
    rw [hi]
    arg 1
    rw [ha]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring
end WP.V5.Spectral.FilledCurvature
