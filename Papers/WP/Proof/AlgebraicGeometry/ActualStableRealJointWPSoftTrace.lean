import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftMinimum

/-! The smooth minimum preserves nonpositive directional Laplacians. -/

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

open Real (smoothTransition)

theorem softMin_dir {q : E → ℝ} (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ q x)
    (u : E) : dir u (softMin f q) x =
      dir u f x - smoothTransition (f x - q x) * (dir u f x - dir u q x) := by
  have h := (hf).hasFDerivAt
  have k := (hq).hasFDerivAt
  have he := h.sub ((ramp_deriv (f x - q x)).comp_hasFDerivAt x (h.sub k))
  change fderiv ℝ (f - ramp ∘ (f - q)) x u = _
  rw [he.fderiv]
  simp [dir]

theorem softMin_second {q : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hq : ContDiffAt ℝ ∞ q x)
    (u : E) : dir u (dir u (softMin f q)) x ≤
      (1 - smoothTransition (f x - q x)) * dir u (dir u f) x +
        smoothTransition (f x - q x) * dir u (dir u q) x := by
  have hv : dir u (softMin f q) =ᶠ[𝓝 x]
      fun y => dir u f y - smoothTransition (f y - q y) * (dir u f y - dir u q y) := by
    filter_upwards [(hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      (hq.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy hy'
    exact softMin_dir (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp)) u
  have hd (r : E → ℝ) (h : ContDiffAt ℝ ∞ r x) :
      HasFDerivAt (dir u r) (fderiv ℝ (dir u r) x) x :=
    (((h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)).hasFDerivAt
  have h := (hf.differentiableAt (by simp)).hasFDerivAt
  have k := (hq.differentiableAt (by simp)).hasFDerivAt
  have ht := (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp))
    (f x - q x)).hasDerivAt
  have he := (hd f hf).sub ((ht.comp_hasFDerivAt x (h.sub k)).mul
    ((hd f hf).sub (hd q hq)))
  rw [dir, hv.fderiv_eq]
  change fderiv ℝ (dir u f - (smoothTransition ∘ (f - q)) * (dir u f - dir u q)) x u ≤ _
  rw [he.fderiv]
  simp [dir]
  have hn : 0 ≤ deriv smoothTransition (f x - q x) := Real.smoothTransition.monotone.deriv_nonneg
  nlinarith only [mul_nonneg hn (sq_nonneg (fderiv ℝ f x u - fderiv ℝ q x u))]

theorem softMin_trace {q : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hq : ContDiffAt ℝ ∞ q x)
    (u v : E) (h : dir u (dir u f) x + dir v (dir v f) x ≤ 0)
    (k : dir u (dir u q) x + dir v (dir v q) x ≤ 0) :
    dir u (dir u (softMin f q)) x + dir v (dir v (softMin f q)) x ≤ 0 := by
  apply (add_le_add (softMin_second hf hq u) (softMin_second hf hq v)).trans
  linarith only [mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (Real.smoothTransition.le_one (f x - q x))) h,
    mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg (f x - q x)) k]

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
