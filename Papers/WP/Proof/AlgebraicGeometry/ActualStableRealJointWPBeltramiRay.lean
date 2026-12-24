import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiTrace

/-! Radial and angular derivatives of fluxes in polar coordinates. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

def unit (θ : ℝ) : ℂ := Complex.exp (θ * I)

def ray (r θ : ℝ) : ℂ := r • unit θ
def rad (v : ℂ) (θ : ℝ) : ℝ := (v * unit (-θ)).re
def tan (v : ℂ) (θ : ℝ) : ℝ := (v * unit (-θ)).im
def part (f : ℂ → ℂ) (v : ℂ) (r θ : ℝ) :=
  rad v θ • (f (ray r θ) + r • fderiv ℝ f (ray r θ) (unit θ))

theorem ray_norm (r θ : ℝ) : ‖ray r θ‖ = |r| := by
  rw [ray, norm_smul, Real.norm_eq_abs, unit, norm_exp_ofReal_mul_I, mul_one]

theorem ray_polar (r θ : ℝ) : Complex.polarCoord.symm (r, θ) = ray r θ := by
  rw [ray, unit, real_smul, exp_ofReal_mul_I, Complex.polarCoord_symm_apply]

theorem split_dir (v : ℂ) (θ : ℝ) :
    rad v θ • unit θ + tan v θ • (unit θ * I) = v := by
  rw [rad, tan, real_smul, real_smul]
  calc
    _ = ((v * unit (-θ)).re + (v * unit (-θ)).im * I) * unit θ := by ring
    _ = v := by
      rw [re_add_im, mul_assoc, unit, unit, ofReal_neg, neg_mul, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one]

theorem radial {f : ℂ → ℂ} (v : ℂ) (r θ : ℝ) (h : DifferentiableAt ℝ f (ray r θ)) :
    HasDerivAt (fun s => rad v θ • (s • f (ray s θ))) (part f v r θ) r := by
  have hg : HasDerivAt (fun s => ray s θ) (unit θ) r := by
    simpa only [one_smul, ray] using! (hasDerivAt_id' r).smul_const (unit θ)
  have hf := h.hasFDerivAt.comp_hasDerivAt r hg
  simpa only [one_smul, part, Function.comp_apply, add_comm] using!
    (((hasDerivAt_id' r).smul hf).const_smul (rad v θ))

private theorem du (θ : ℝ) : HasDerivAt unit (unit θ * I) θ := by
  simpa only [unit, ofReal_one, one_mul] using!
    ((hasDerivAt_id' θ).ofReal_comp.mul_const I).cexp

private theorem dt (v : ℂ) (θ : ℝ) : HasDerivAt (tan v) (-rad v θ) θ := by
  have h₁ : HasDerivAt (fun t : ℝ => unit (-t)) (-(unit (-θ) * I)) θ := by
    simpa only [neg_smul, one_smul] using! (du (-θ)).scomp θ (hasDerivAt_id' θ).neg
  have h := ((ContinuousLinearMap.mul ℝ ℂ) v).hasFDerivAt.comp_hasDerivAt θ h₁
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt θ h
  have he : ((ContinuousLinearMap.mul ℝ ℂ) v) (-(unit (-θ) * I)) = -(v * unit (-θ)) * I := by
    change v * _ = _
    ring
  rw [he, imCLM_apply, mul_I_im, neg_re] at hi
  exact hi

theorem angular {f : ℂ → ℂ} (v : ℂ) (r θ : ℝ) (h : DifferentiableAt ℝ f (ray r θ)) :
    HasDerivAt (fun u => tan v u • f (ray r u))
      (r • fderiv ℝ f (ray r θ) v - part f v r θ) θ := by
  have hg : HasDerivAt (ray r) (r • (unit θ * I)) θ := (du θ).const_smul r
  have hf := h.hasFDerivAt.comp_hasDerivAt θ hg
  have he := (dt v θ).smul hf
  have hx := congrArg (fderiv ℝ f (ray r θ)) (split_dir v θ)
  rw [map_add, map_smul, map_smul] at hx
  rw [map_smul, neg_smul, smul_comm (tan v θ) r] at he
  rw [← hx, part, smul_add, smul_add, smul_comm (rad v θ) r]
  convert! he using 1
  dsimp
  abel

end WP.Analysis.PlanarRegularity.Beltrami
