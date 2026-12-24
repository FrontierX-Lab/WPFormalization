import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCorrection

/-! Harmonic removal of the simple logarithmic pole after a holomorphic change of parameter. -/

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


open Physical.Liouville Relative
variable {d : ℕ}
local notation "B" => Model d × ℂ
local notation "J" => Hermitian.J d
local notation "K" => prodJ (J)
local notation "u" => ver (Model d) 1
local notation "v" => ver (Model d) Complex.I
variable {z : ℂ} {φ : Model d × ℂ → ℝ} {p : Model d × ℂ}

variable {W : Model d × ℂ → ℝ}
local notation "Z" => (ver (Model d) 1, ver (Model d) Complex.I)

open InnerProductSpace

theorem corrected_centre (σ : Model d → ℂ) (x : Model d)
    {δ a b : ℂ → ℂ} (hd : AnalyticAt ℂ δ (σ x)) (hd' : deriv δ (σ x) ≠ 0)
    (h₀ : δ (σ x) = 0) (ha : AnalyticAt ℂ a (σ x)) (ha' : a (σ x) ≠ 0)
    (hb : AnalyticAt ℂ b (σ x)) (hb' : b (σ x) ≠ 0)
    (he : ∀ᶠ w in 𝓝[≠] (σ x), ∃ φ : ℝ,
      W (x, w) = Real.log (Complex.normSq (a w) *
        (Complex.normSq (b w / δ w) / (2 * Real.exp φ))) ∧
      nativeLog W (x, w) = φ + Real.log (Complex.normSq (deriv δ w))) :
    HarmonicAt (fun w => leafCorrection W σ (x, w)) 0 := by
  let c := (a * b * deriv δ) / dslope δ (σ x)
  have hn : dslope δ (σ x) (σ x) ≠ 0 := by rw [dslope_same]; exact hd'
  have hc : AnalyticAt ℂ c (σ x) :=
    ((ha.mul hb).mul hd.deriv).div (slope_holomorphic hd) hn
  have hc' : c (σ x) ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha' hb') hd') hn
  let g (w : ℂ) := σ x + w
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.add analyticAt_id
  have hg' : g 0 = σ x := add_zero _
  apply fill_at_zero (c := c ∘ g) (AnalyticAt.comp (show AnalyticAt ℂ c (g 0) from hg'.symm ▸ hc)
    hg) (by rw [Function.comp_apply, hg']; exact hc')
  have ht : Tendsto g (𝓝[≠] 0) (𝓝[≠] (σ x)) := by
    have hi := ((hasDerivAt_id' (0 : ℂ)).const_add (σ x)).tendsto_nhdsNE one_ne_zero
    simpa only [add_zero] using hi
  have hq := hd.differentiableAt.hasDerivAt.tendsto_nhdsNE hd'
  rw [h₀] at hq
  have hj := ht.mono_right nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually he, ht.eventually self_mem_nhdsWithin,
    (hq.comp ht).eventually self_mem_nhdsWithin, hj.eventually (ha.continuousAt.eventually_ne ha'),
    hj.eventually (hb.continuousAt.eventually_ne hb'),
    hj.eventually (hd.deriv.continuousAt.eventually_ne hd')] with w hw h h' hw' h₁ h₂ h₃
  obtain ⟨φ, hφ, hφ'⟩ := h
  change W (x, g w) + nativeLog W (x, g w) + 2 * Real.log ‖w‖ = unitLog (c ∘ g) w
  have hs : dslope δ (σ x) (g w) = δ (g w) / w := by
    rw [dslope_of_ne δ (show g w ≠ σ x from h'), slope_def_field, h₀, sub_zero,
      show g w - σ x = w from add_sub_cancel_left _ _]
  have h₄ : δ (g w) ≠ 0 := hw'
  rw [hφ, hφ', log_cusp_unit (show w ≠ 0 from hw) h₁ h₂ h₄ h₃,
    unitLog, Function.comp_apply]
  simp only [c, Pi.div_apply, Pi.mul_apply, hs]

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
