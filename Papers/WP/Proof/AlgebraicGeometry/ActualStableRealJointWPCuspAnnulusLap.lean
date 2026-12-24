import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAnnulusJet

/-! Cancellation of the large logarithmic terms in the Laplacian. -/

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


theorem dd_formula (hf : ContDiffAt ℝ ∞ f z) :
    dd f z = -(4 * π)⁻¹ * (dir 1 (dir 1 f) z + dir Complex.I (dir Complex.I f) z) := by
  have h₁ : Radial.J 1 = Complex.I := mul_one _
  have h₂ : Radial.J Complex.I = -1 := Complex.I_mul_I
  rw [dd, hessian, h₁, h₂, second_dir hf, second_dir hf, second_dir hf, map_neg]
  ring

theorem annulus_near (a : ℝ) (hz : z ≠ 0) :
    annulus a =ᶠ[𝓝 z] profile ∘ (fun w => logSquare w / a) :=
  (eventually_ne_nhds hz).mono fun _ h => ite_eq_right h

theorem annulus_dd (a : ℝ) (hz : z ≠ 0) :
    dd (annulus a) z = -(4 * π)⁻¹ * (deriv (deriv profile) (logSquare z / a) *
      ((dir 1 logSquare z / a) ^ 2 + (dir Complex.I logSquare z / a) ^ 2)) := by
  have he := annulus_near a hz
  change hessian Radial.J _ 1 Complex.I z = _
  rw [Relative.congr _ he]
  have h := profile_smooth.contDiffAt.comp z ((log_square_smooth hz).div_const a)
  rw [← dd, dd_formula h, profile_second profile_smooth hz, profile_second profile_smooth hz,
    eq_neg_of_add_eq_zero_left (log_square_zero hz)]
  ring

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
