import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryTilt

/-! The energy potential also includes the height differential. -/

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


open ContinuousAlternatingMap
namespace Boundary

variable {d : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge
open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
local notation "J" => SmoothCurves.rotation d
variable {f : RealModel d → ℝ} {x : RealModel d}

def axisMass (f h : E → ℝ) (x u : E) :=
  burden f u (J u) x + (dir u h x) ^ 2 + ‖u‖ ^ 2

def combined (B M : ℝ) (f s : E → ℝ) (x : E) :=
  (4 * π * M) * (tilt B f x + s x)

variable {s : RealModel d → ℝ}

theorem combined_smooth (hf : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ s x) (B M : ℝ) :
    ContDiffAt ℝ ∞ (combined B M f s) x := by
  unfold combined tilt
  fun_prop

theorem combined_second (hf : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ s x)
    (B M : ℝ) (u : E) :
    dir u (dir u (combined B M f s)) x = 4 * π * M *
      (dir u (dir u (tilt B f)) x + dir u (dir u s) x) := by
  have ht : ContDiffAt ℝ ∞ (tilt B f) x := by unfold tilt; fun_prop
  have he : dir u (combined B M f s) =ᶠ[𝓝 x] fun y =>
      4 * π * M * (dir u (tilt B f) y + dir u s y) := by
    filter_upwards [(ht.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      (hs.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y h₁ h₂
    have h := ((h₁.differentiableAt_one.hasFDerivAt.fun_add
      h₂.differentiableAt_one.hasFDerivAt).const_mul (4 * π * M))
    unfold combined
    rw [dir,h.fderiv]
    rfl
  have hd {g : E → ℝ} (hg : ContDiffAt ℝ ∞ g x) : DifferentiableAt ℝ (dir u g) x :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp) |>.clm_apply
      (differentiableAt_const _)
  have h := ((hd ht).hasFDerivAt.fun_add (hd hs).hasFDerivAt).const_mul (4 * π * M)
  rw [dir, he.fderiv_eq,h.fderiv]
  rfl

theorem combined_bound {B M K : ℝ} (hf : ‖f x‖ ≤ B) (hs : ‖s x‖ ≤ K) :
    ‖combined B M f s x‖ ≤ ‖4 * π * M‖ * ((2 * B + 1) ^ 2 / 2 + K) := by
  rw [combined, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (tilt_bound hf) hs)) (norm_nonneg _)

theorem combined_trace {B M : ℝ} (hm : 0 ≤ M) (hf : ContDiffAt ℝ ∞ f x)
    (hs : ContDiffAt ℝ ∞ s x) (hb : ‖f x‖ ≤ B) {h : E → ℝ} (u : E)
    (ht : dir u (dir u f) x + dir (J u) (dir (J u) f) x ≤ 0)
    (hh : dir u (dir u s) x + dir (J u) (dir (J u) s) x ≤ -(dir u h x) ^ 2 - ‖u‖ ^ 2) :
    let g := combined B M f s
    dir u (dir u g) x + dir (J u) (dir (J u) g) x ≤ -(4 * π * M) * axisMass f h x u := by
  dsimp only
  rw [combined_second hf hs,combined_second hf hs,← mul_add,neg_mul,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold axisMass
  linarith only [tilt_burden hf hb u (J u) ht, hh]


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
