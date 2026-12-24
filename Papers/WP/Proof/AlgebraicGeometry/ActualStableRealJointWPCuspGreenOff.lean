import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSubGreen

/-! No boundary mass remains in Green duality across a complete cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}

theorem green_off (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hi : ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * f z) (ball (0 : ℂ) r))
    (hd : Integrable (fun z => w z * dd f z)) :
    (∫ z, w z * dd f z) = ∫ z, f z * dd w z := by
  obtain ⟨N, H, hH, hh⟩ := shield_bound hw hf hi
  let F := fun j z => shield w (N + j) z * dd f z
  let G := fun j z => f z * dd (shield w (N + j)) z
  have h₁ : Tendsto (fun j => ∫ z, F j z) atTop (𝓝 (∫ z, w z * dd f z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖w z * dd f z‖) (fun j => (shield_green hw hf _).1.aestronglyMeasurable)
      hd.norm ?_ ?_
    · intro j
      filter_upwards with z
      unfold F shield
      rw [Pi.mul_apply, mul_right_comm, norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      exact (Real.norm_of_nonneg (annulus_range _ _).1).le.trans (annulus_range _ _).2
    filter_upwards [no_origin] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [shield_off (w := w) N hz] with j hj
    exact congrArg (· * dd f z) hj.self_of_nhds.symm
  have h₂ : Tendsto (fun j => ∫ z, G j z) atTop (𝓝 (∫ z, f z * dd w z)) := by
    refine tendsto_integral_of_dominated_convergence H
      (fun j => (shield_right hw hf _).aestronglyMeasurable)
      hH (fun j => Eventually.of_forall (hh j)) ?_
    filter_upwards [no_origin] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [shield_off (w := w) N hz] with j hj
    exact congrArg (f z * ·) (Relative.congr Radial.J hj.symm 1 Complex.I)
  exact tendsto_nhds_unique h₁
    (h₂.congr' (Eventually.of_forall fun j => (shield_green hw hf _).2.symm))

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
