import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffInput

/-! A compactly supported flux in an arbitrary real tangent direction. -/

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
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume :
    Measure E)]
  {f η : E → ℝ} {s : Set E} {x : E} {B : ℝ}

theorem integral_direction (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : E) :
    Integrable (dir u f) ∧ (∫ x, dir u f x) = 0 := by
  have hi : Integrable (dir u f) :=
    (smooth_dir hf u).continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ u)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : E => (1 : ℝ)) (g := f) (v := u) (μ := volume)
    (by simp) (by simp only [one_mul]; exact hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  exact ⟨hi, by simpa [dir] using h⟩

def flux (η f : E → ℝ) (B : ℝ) (u x : E) : ℝ :=
  η x ^ 2 * (B + 1 - f x) * dir u f x

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume :
  Measure E)] in
theorem flux_off (hx : x ∉ tsupport η) (B : ℝ) (f : E → ℝ) (u : E) :
    flux η f B u =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
  simp [flux, hz]

theorem flux_integral (he : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hf : ∀ x ∈ tsupport η, ContDiffAt ℝ ∞ f x) (B : ℝ) (u : E) :
    Integrable (dir u (flux η f B u)) ∧ (∫ x, dir u (flux η f B u) x) = 0 := by
  apply integral_direction
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport η
    · have hd : ContDiffAt ℝ ∞ (dir u f) x :=
        ((hf x hx).fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
      exact ((he.contDiffAt.pow 2).mul (contDiffAt_const.sub (hf x hx))).mul hd
    exact contDiffAt_const.congr_of_eventuallyEq (flux_off hx B f u)
  exact HasCompactSupport.intro hk (fun x hx => (flux_off hx B f u).self_of_nhds)

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
