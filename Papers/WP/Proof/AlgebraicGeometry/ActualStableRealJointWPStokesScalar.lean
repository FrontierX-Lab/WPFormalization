import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesLevi

/-! A compact change of a superharmonic potential controls its full Monge–Ampère mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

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

theorem dc_support {q : E → ℝ} :
    tsupport (dc J f - dc J q) ⊆ tsupport (f - q) := by
  intro y hy
  by_contra h
  have he : f =ᶠ[𝓝 y] q := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    exact sub_eq_zero.mp hz
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
  filter_upwards [he.eventuallyEq_nhds] with z hz
  simp only [Pi.sub_apply,dc,hz.fderiv_eq,sub_self,Pi.zero_apply]

theorem stokes_scalar {K : Set E} (hk : IsCompact K) (a : ℕ → E → ℝ) (b : E → ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ContDiff ℝ ∞ b)
    (hs : ∀ j, tsupport (a j - b) ⊆ K)
    (hn : ∀ j, ∀ y ∈ K, ∀ u, dir u (dir u (a j)) y + dir (J u) (dir (J u) (a j)) y ≤ 0)
    {U : Set E} (hu : MeasurableSet U) (hi : U ⊆ K)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f y)
    (he : ∀ y ∈ U, ∀ᶠ j in atTop, ∀ u, dir u (dir u (a j)) y +
      dir (J u) (dir (J u) (a j)) y = dir u (dir u f) y + dir (J u) (dir (J u) f) y) :
    IntegrableOn (fun y => liouville (extDeriv (dc J f) y)) U := by
  have hd {q : E → ℝ} (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (dc J q) :=
    contDiff_iff_contDiffAt.mpr fun _ => dc_smooth J hq.contDiffAt
  refine stokes_integrable hk (fun j => dc J (a j)) (dc J b) (fun j => hd (ha j)) (hd hb)
    (fun j => dc_support.trans (hs j)) (fun j y hy =>
      scalar_nonnegative (ha j).contDiffAt (hn j y hy)) hu hi ?_ ?_
  · intro y hy
    have hg := (dc_smooth J (hf y hy)).fderiv_right (m := ∞) (by simp)
    exact ((liouville_continuous d).continuousAt.comp
      ((alternatizeUncurryFinCLM ℝ E ℝ).continuous.continuousAt.comp
        hg.continuousAt)).continuousWithinAt
  intro y hy
  filter_upwards [he y hy] with j hj
  exact congrArg liouville (scalar_equal (ha j).contDiffAt (hf y hy) hj).symm


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
