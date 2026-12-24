import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinPrimitive

/-! The antiholomorphic derivative under a holomorphic change of fibre coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

local notation "Δ" => mirror ((1, Complex.I) : ℂ × ℂ)

theorem spin_anti_comp {f F : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℂ F z)
    (hf : DifferentiableAt ℝ f (F z)) :
    dz Δ (f ∘ F) z = conj (deriv F z) * dz Δ f (F z) := by
  let L := fderiv ℝ f (F z)
  have he (v : ℂ) : L v = v.re • L 1 + v.im • L Complex.I := by
    rw [← map_smul,← map_smul,← map_add]
    simp [Complex.real_smul,Complex.re_add_im]
  unfold dz rd
  rw [fderiv_comp _ hf (ha.restrictScalars ℝ),
    (ha.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change 2⁻¹ * L (1 * deriv F z) - Complex.I / 2 * L (-Complex.I * deriv F z) =
    conj (deriv F z) * (2⁻¹ * L 1 - Complex.I / 2 * L (-Complex.I))
  rw [one_mul,map_neg,he (deriv F z),he (-Complex.I * deriv F z)]
  apply Complex.ext <;> simp [Complex.real_smul] <;> ring

theorem spin_anti_transport {f g F a : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (ha : AnalyticAt ℂ a z)
    (hf : SmoothAt f z) (hg : SmoothAt g (F z))
    (he : g ∘ F - a =ᶠ[𝓝 z] f * deriv F) :
    deriv F z * dz Δ f z = conj (deriv F z) * dz Δ g (F z) := by
  have hh : SmoothAt (g ∘ F) z := hg.comp z (hF.contDiffAt.restrict_scalars ℝ)
  have h := dz_congr he Δ
  rw [dz_sub _ hh (ha.contDiffAt.restrict_scalars ℝ),
    dz_mul _ hf (hF.deriv.contDiffAt.restrict_scalars ℝ),anti_hol_zero ha,
    anti_hol_zero hF.deriv,sub_zero,mul_zero,add_zero,
    spin_anti_comp hF.differentiableAt (hg.differentiableAt (by simp))] at h
  exact (mul_comm _ _).trans h.symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
