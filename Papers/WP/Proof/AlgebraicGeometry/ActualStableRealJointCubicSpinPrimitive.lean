import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowQuadraticHol

/-! A fibre primitive for the WP trace of the difference of two local lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

local notation "D₀" => mirror ((1, Complex.I) : ℂ × ℂ)

theorem anti_hol_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    dz (D₀) f z = 0 := by
  have hd := hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [dz,rd,rd,hd.fderiv]
  change 2⁻¹ * ((1 : ℂ) * deriv f z) -
    Complex.I / 2 * (-Complex.I * deriv f z) = 0
  ring_nf
  simp [Complex.I_sq]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Z" => (((0, 1), (0, Complex.I)) : (E × ℂ) × (E × ℂ))

theorem anti_fibre {f : E × ℂ → ℂ} {x : E} {z : ℂ} (hf : SmoothAt f (x, z)) :
    dz (D₀) (fun w => f (x, w)) z = dz (mirror Z) f (x, z) := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x z)
  simp only [Function.comp_def] at hd
  rw [dz,rd,rd,hd.fderiv,dz,rd,rd]
  change _ - _ * (fderiv ℝ f (x, z) (0, -Complex.I)) =
    _ - _ * (fderiv ℝ f (x, z) (-(0, Complex.I)))
  rw [Prod.neg_mk,neg_zero]
  rfl

theorem anti_primitive {f : E × ℂ → ℂ} {x : E} {z : ℂ} (hf : SmoothAt f (x, z))
    {g q : ℂ → ℂ} (hg : AnalyticAt ℂ g z) (hq : AnalyticAt ℂ q z) :
    dz (D₀) (fun w => (f (x, w) - g w) * q w) z = dz (mirror Z) f (x, z) * q z := by
  have h₀ : SmoothAt (fun w => f (x, w)) z :=
    hf.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have h₁ : SmoothAt g z := hg.contDiffAt.restrict_scalars ℝ
  have h₂ : SmoothAt q z := hq.contDiffAt.restrict_scalars ℝ
  change dz (D₀) (((fun w => f (x, w)) - g) * q) z = _
  have h₃ : SmoothAt ((fun w => f (x, w)) - g) z := h₀.sub h₁
  rw [dz_mul _ h₃ h₂,dz_sub _ h₀ h₁,anti_hol_zero hg,anti_hol_zero hq,
    mul_zero,add_zero,sub_zero,anti_fibre hf]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
