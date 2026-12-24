import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPeak

/-! The simple zero of a logarithmic coordinate cancels the moving-mark divisor. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

theorem log_factor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hn : deriv f 0 ≠ 0) (d : ℕ) (hd : d = 0 ∨ d = 1) (hz : f 0 = 0 ↔ d = 1) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ ∀ z, f z = v z * z ^ d := by
  rcases hd with rfl|rfl
  · exact ⟨f,hf,fun h => Nat.zero_ne_one (hz.mp h),fun z => by simp⟩
  obtain ⟨p,hp⟩ := hf
  have he := hz.mpr rfl
  refine ⟨dslope f 0,⟨_,hp.has_fpower_series_dslope_fslope⟩,by rwa [dslope_same],?_⟩
  intro z
  by_cases hs : z = 0
  · simp [hs,he]
  rw [dslope_of_ne _ hs,slope_def_field,he,sub_zero,sub_zero,pow_one,div_mul_cancel₀ _ hs]

theorem log_remove (a b c d e : ℂ) (h m : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    Real.log (Complex.normSq (a / (b * e)) / (2 * Real.exp h)) - m + h +
      Real.log (Complex.normSq (c * e)) - Real.log (Complex.normSq d) =
      Real.log (Complex.normSq (a / b)) - Real.log 2 - m +
        Real.log (Complex.normSq c) - Real.log (Complex.normSq d) := by
  have ht := (Complex.normSq_pos.mpr he).ne'
  have h₁ := (Complex.normSq_pos.mpr (div_ne_zero ha hb)).ne'
  have h₂ := (Complex.normSq_pos.mpr hc).ne'
  rw [← div_div a b e,map_div₀,Complex.normSq_mul,
    Real.log_div (div_ne_zero h₁ ht) (by positivity),Real.log_div h₁ ht,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul h₂ ht]
  ring

theorem log_difference {f g : ℂ → ℝ} {z : ℂ}
    (hf : LogFrame f z) (hg : LogFrame g z) : LogFrame (f - g) z := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  refine ⟨u-v,hu.sub hv,?_⟩
  filter_upwards [he,he'] with w hw hw'
  rw [Pi.sub_apply,Pi.sub_apply,hw,hw',Complex.sub_re,mul_sub]

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
