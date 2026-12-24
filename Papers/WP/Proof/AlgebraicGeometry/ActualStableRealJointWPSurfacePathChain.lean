import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCoeff

/-! Conformal changes of the source coordinate preserve the Beltrami equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open Complex

theorem plane_decomposition (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L I := by
  have h : z = z.re • (1 : ℂ) + z.im • I := by simp [real_smul]
  exact (congrArg L h).trans (by rw [map_add,map_smul,map_smul,real_smul,real_smul])

theorem conjugate_factor (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z + I * L (I * z) = star z * (L 1 + I * L I) ∧
    L z - I * L (I * z) = z * (L 1 - I * L I) := by
  have hc : star z = (z.re : ℂ) - z.im * I := by
    apply Complex.ext <;> simp
  rw [plane_decomposition L z,plane_decomposition L (I*z),hc]
  simp only [mul_re,mul_im,I_re,I_im,zero_mul,one_mul,zero_sub,zero_add,ofReal_neg]
  constructor
  · linear_combination (z.im : ℂ) * L I * Complex.I_sq
  · conv_rhs => lhs; rw [← re_add_im z]
    linear_combination (z.im : ℂ) * L I * Complex.I_sq

theorem transport_equation {G f : ℂ → ℂ} {z m : ℂ} (hg : DifferentiableAt ℂ G z)
    (hd : deriv G z ≠ 0) (hf : DifferentiableAt ℝ f (G z))
    (he : dbar f (G z) = m * dz f (G z)) :
    dbar (f ∘ G) z = (star (deriv G z) / deriv G z * m) * dz (f ∘ G) z := by
  have h := (hf.hasFDerivAt.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
  obtain ⟨ha,hb⟩ := conjugate_factor (fderiv ℝ f (G z)) (deriv G z)
  let L := fderiv ℝ f (G z)
  let v := deriv G z
  simp only [dbar,dz,h]
  change L (1 * v) + I * L (I * v) = (star v / v * m) * (L (1 * v) - I * L (I * v))
  rw [one_mul]
  rw [ha,hb,show fderiv ℝ f (G z) 1 + I * fderiv ℝ f (G z) I = m * dz f (G z) from he]
  unfold dz
  unfold v
  field_simp

end WP.Analysis.PlanarRegularity.Beltrami
