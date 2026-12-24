import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftTrace

/-! Directional traces for local barriers and regularized potentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g₁ : E → ℝ} {x : E}

def planeTrace (f : E → ℝ) (u v x : E) : ℝ :=
  dir u (dir u f) x + dir v (dir v f) x

theorem planeTrace_congr (h : f =ᶠ[𝓝 x] g₁) (u v : E) :
    planeTrace f u v x = planeTrace g₁ u v x := by
  have he (w : E) : dir w f =ᶠ[𝓝 x] dir w g₁ := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [dir,dir,hy.fderiv_eq]
  unfold planeTrace
  change fderiv ℝ (dir u f) x u + fderiv ℝ (dir v f) x v = _
  rw [(he u).fderiv_eq,(he v).fderiv_eq]
  rfl

theorem planeTrace_shift (c : ℝ) (hf : ContDiffAt ℝ ∞ f x) (u v : E) :
    planeTrace (fun y => f y + c) u v x = planeTrace f u v x := by
  have hd (w : E) : dir w (fun y => f y + c) =ᶠ[𝓝 x] dir w f := by
    filter_upwards [(hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy
    rw [dir,dir,((hy.differentiableAt (by simp)).hasFDerivAt.add_const c).fderiv]
  unfold planeTrace
  change fderiv ℝ (dir u (fun y => f y + c)) x u +
    fderiv ℝ (dir v (fun y => f y + c)) x v = _
  rw [(hd u).fderiv_eq,(hd v).fderiv_eq]
  rfl

theorem planeTrace_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g₁ x) (c : ℝ)
    (u v : E) :
    planeTrace (fun y => f y + c * g₁ y) u v x = planeTrace f u v x + c * planeTrace g₁ u v x := by
  have hd (w : E) (h : E → ℝ) (hh : ContDiffAt ℝ ∞ h x) :
      DifferentiableAt ℝ (dir w h) x :=
    ((hh.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have he (w : E) :
      dir w (fun y => f y + c * g₁ y) =ᶠ[𝓝 x] fun y => dir w f y + c * dir w g₁ y := by
    filter_upwards [(hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy hy'
    have h := (hy.differentiableAt (by simp)).hasFDerivAt
    have h' := (hy'.differentiableAt (by simp)).hasFDerivAt
    rw [dir,(h.fun_add (h'.const_mul c)).fderiv]
    simp [dir]
  have ha (w : E) : dir w (dir w (fun y => f y + c * g₁ y)) x =
      dir w (dir w f) x + c * dir w (dir w g₁) x := by
    rw [dir,(he w).fderiv_eq,((hd w f hf).hasFDerivAt.fun_add
      ((hd w g₁ hg).hasFDerivAt.const_mul c)).fderiv]
    simp [dir]
  unfold planeTrace
  rw [ha,ha]
  ring

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
