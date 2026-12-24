import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMaximum

/-! A local minimum of the logarithmic ratio of two hyperbolic metrics is nonnegative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Relative
local notation "Z₀" => (ver E 1, ver E Complex.I)
variable {f g : E × ℂ → ℝ} {x : E} {z : ℂ}

theorem fibre_minimum (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h₁ : Equation Z₀ (asComplex f) (x, z)) (h₂ : Equation Z₀ (asComplex g) (x, z))
    (hm : ∀ᶠ w in 𝓝 z, f (x, z) - g (x, z) ≤ f (x, w) - g (x, w)) :
    0 ≤ f (x, z) - g (x, z) := by
  have h (u : ℂ) :
      dir (ver E u) (dir (ver E u) g) (x, z) ≤ dir (ver E u) (dir (ver E u) f) (x, z) := by
    apply ray_comparison hf hg
    have ht : Tendsto (ray z u) (𝓝 0) (𝓝 z) := by
      simpa only [ray_zero] using (ray_derivative z u 0).continuousAt.tendsto
    filter_upwards [ht.eventually hm] with t hh
    have he : ray (x, z) (ver E u) t = (x, ray z u t) :=
      Prod.ext (by simp [ray, ver]) rfl
    rw [he]
    exact hh
  have hy := add_le_add (h 1) (h Complex.I)
  rw [laplace_eq hg h₂, laplace_eq hf h₁] at hy
  exact sub_nonneg.mpr (Real.exp_le_exp.mp
    ((mul_le_mul_iff_right₀ (by norm_num : 0 < (4 : ℝ))).mp hy))

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
