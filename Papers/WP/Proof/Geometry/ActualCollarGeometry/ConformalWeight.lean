import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CollarGeometry

/-- Exact normal rho-to-weight conversion. This is actual Laplacian
linearity of log(rho^2)=2logrho, not a convention about curvature. -/
theorem laplacian_log_square (rho:ℂ→ℝ) (z:ℂ)
    (hrho:ContDiffAt ℝ 2 rho z) (hpos:0<rho z):
    Laplacian.laplacian (fun w:ℂ=>Real.log ((rho w)^2)) z=
      2*Laplacian.laplacian (fun w:ℂ=>Real.log (rho w)) z:=by
  have heq:(fun w:ℂ=>Real.log ((rho w)^2))=
      (2:ℝ) • (fun w:ℂ=>Real.log (rho w)):=by
    funext w
    simp only [Real.log_pow,Nat.cast_ofNat,Pi.smul_apply,smul_eq_mul]
  rw [heq]
  simpa only [smul_eq_mul] using InnerProductSpace.laplacian_smul (2:ℝ) (hrho.log hpos.ne')

/-- The exact w=rho^2 curvature normalization used by the normal actual
conformal atlas: -Delta(log w)/(2w)=-rho^(-2)Delta(logrho). -/
theorem curvature_weight_identity (rho:ℂ→ℝ) (z:ℂ)
    (hrho:ContDiffAt ℝ 2 rho z) (hpos:0<rho z):
    (-1/(rho z)^2)*Laplacian.laplacian (fun w:ℂ=>Real.log (rho w)) z=
      -(Laplacian.laplacian (fun w:ℂ=>Real.log ((rho w)^2)) z)/(2*(rho z)^2):=by
  rw [laplacian_log_square rho z hrho hpos]
  ring

end WP.V5.Spectral.CollarGeometry
