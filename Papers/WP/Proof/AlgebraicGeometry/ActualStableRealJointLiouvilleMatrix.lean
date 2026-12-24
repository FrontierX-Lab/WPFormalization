import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvillePositive

/-! Directional derivatives of the real trace-free connection in a hyperbolic frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman


def partialMat (v : E) (A : E → Mat) (x : E) : Mat :=
  Matrix.of fun i j => dir v (fun p => A p i j) x

theorem partial_sl {f : E → ℂ} {g : E → ℝ} {x : E}
    (hf : SmoothAt f x) (hg : ContDiffAt ℝ ∞ g x) (v : E) :
    partialMat v (fun p => sl (f p) (g p)) x = sl (rd v f x) (dir v g x) := by
  have hr := (Complex.reCLM.hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt)
  have hi := (Complex.imCLM.hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt)
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [partialMat, Matrix.of_apply, sl]
  · exact congrArg (fun t : E →L[ℝ] ℝ => t v) hr.fderiv
  · exact congrArg (fun t : E →L[ℝ] ℝ => t v) (hi.sub hd).fderiv
  · exact congrArg (fun t : E →L[ℝ] ℝ => t v) (hi.add hd).fderiv
  · exact congrArg (fun t : E →L[ℝ] ℝ => t v) hr.neg.fderiv

theorem sl_sub (a b : ℂ) (r t : ℝ) : sl a r - sl b t = sl (a-b) (r-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl] <;> ring

theorem sl_add (a b : ℂ) (r t : ℝ) : sl a r + sl b t = sl (a+b) (r+t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl] <;> ring

theorem sl_zero : sl 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl]

def root (φ : E → ℝ) := asComplex (fun p => scale (φ p))

theorem root_smooth {φ : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ φ x) :
    SmoothAt (root φ) x := asComplex_smooth ((h.div_const 2).exp.div_const _)

theorem root_deriv {φ : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ φ x) (v : E) :
    rd v (root φ) x = root φ x * (dir v φ x : ℂ) / 2 := by
  have hd := ((((h.differentiableAt (by simp)).hasFDerivAt.mul_const (2⁻¹ : ℝ)).exp).mul_const
    (Real.sqrt 2)⁻¹).fderiv
  have hs : ContDiffAt ℝ ∞ (fun p => scale (φ p)) x := (h.div_const 2).exp.div_const _
  rw [root, rd_real hs]
  unfold dir asComplex scale
  simp only [div_eq_mul_inv]
  rw [hd]
  simp
  ring

theorem rd_mul {f g : E → ℂ} {x : E} (hf : SmoothAt f x) (hg : SmoothAt g x) (v : E) :
    rd v (fun p => f p * g p) x = rd v f x * g x + f x * rd v g x := by
  simp only [rd,fderiv_fun_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    _root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem rd_const_mul {f : E → ℂ} {x : E} (hf : SmoothAt f x) (c : ℂ) (v : E) :
    rd v (fun p => c * f p) x = c * rd v f x := by
  rw [rd_mul contDiffAt_const hf]
  simp [rd]

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
