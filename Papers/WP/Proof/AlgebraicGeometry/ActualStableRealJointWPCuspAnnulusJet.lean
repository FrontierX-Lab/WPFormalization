import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAnnulus

/-! First and second directional derivatives through the logarithmic shell. -/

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


variable {a : ℝ} {P : ℝ → ℝ}
local notation "q" a:max => (fun w => logSquare w / a)

theorem profile_dir (hP : ContDiff ℝ ∞ P) (hz : z ≠ 0) (a : ℝ) (b : ℂ) :
    dir b (P ∘ q a) z = deriv P (logSquare z / a) * (dir b logSquare z / a) := by
  have hd := (log_square_smooth hz).differentiableAt (by simp)
  have he := ((hP.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
    (hd.hasFDerivAt.mul_const a⁻¹)).fderiv
  simp only [dir, div_eq_mul_inv, he, _root_.smul_apply, smul_eq_mul]
  ring

theorem profile_second (hP : ContDiff ℝ ∞ P) (hz : z ≠ 0) (a : ℝ) (b : ℂ) :
    dir b (dir b (P ∘ q a)) z =
      deriv (deriv P) (logSquare z / a) * (dir b logSquare z / a) ^ 2 +
        deriv P (logSquare z / a) * (dir b (dir b logSquare) z / a) := by
  have hp : ContDiff ℝ ∞ (deriv P) := (hP.of_le (by simp)).deriv'
  have hd := hp.differentiable (by simp) (logSquare z / a)
  have hs := (log_square_smooth hz).div_const a
  have h₁ : DifferentiableAt ℝ (deriv P ∘ q a) z := hd.comp (f := q a) z (hs.differentiableAt (by
    simp))
  have h₂ : DifferentiableAt ℝ (dir b logSquare) z :=
    ((log_square_smooth hz).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp) |>.clm_apply (differentiableAt_const _)
  have he : dir b (P ∘ q a) =ᶠ[𝓝 z]
      (deriv P ∘ q a) * (fun w => dir b logSquare w / a) :=
    (eventually_ne_nhds hz).mono fun _ h => profile_dir hP h a b
  have hm := h₁.hasFDerivAt.mul (h₂.hasFDerivAt.mul_const a⁻¹)
  have hj := profile_dir hp hz a b
  unfold dir at hj he hm ⊢
  rw [he.fderiv_eq]
  simp only [div_eq_mul_inv] at hj hm ⊢
  rw [hm.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, hj, Function.comp_apply]
  ring

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
