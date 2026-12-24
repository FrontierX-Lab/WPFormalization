import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCuspFrame

/-! Harmonic filling of logarithmic frame coefficients across a removable centre. -/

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


open InnerProductSpace
open scoped Classical in
def fillCentre (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z = 0 then limUnder (𝓝[≠] (0 : ℂ)) f else f z

def unitLog (c : ℂ → ℂ) (w : ℂ) := 2 * Real.log ‖c w‖ - Real.log 2

theorem fill_harmonic {f : ℂ → ℝ} {z : ℂ} {c : ℂ → ℂ} (hc : AnalyticAt ℂ c z)
    (hn : c z ≠ 0) (he : ∀ᶠ w in 𝓝 z, w ≠ 0 → f w = unitLog c w) :
    HarmonicAt (fillCentre f) z := by
  have hh : HarmonicAt (unitLog c) z :=
    ((hc.harmonicAt_log_norm hn).const_smul (c := (2 : ℝ))).sub (harmonicAt_const _)
  suffices hf : fillCentre f =ᶠ[𝓝 z] unitLog c from (harmonicAt_congr_nhds hf).mpr hh
  by_cases hz : z = 0
  · subst z
    have ht : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (unitLog c 0)) := by
      apply (hh.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with w hw hw'
      exact (hw' hw).symm
    filter_upwards [he] with w hw
    by_cases hn' : w = 0
    · subst w
      exact (ite_eq_left rfl).trans ht.limUnder_eq
    exact (ite_eq_right hn').trans (hw hn')
  filter_upwards [he, isOpen_compl_singleton.eventually_mem (show z ∈ ({0} : Set ℂ)ᶜ from hz)]
    with w hw hw'
  exact (ite_eq_right (show w ≠ 0 from hw')).trans (hw hw')

theorem fill_at_zero {f : ℂ → ℝ} {c : ℂ → ℂ} (hc : AnalyticAt ℂ c 0)
    (hn : c 0 ≠ 0) (he : f =ᶠ[𝓝[≠] (0 : ℂ)] unitLog c) :
    HarmonicAt (fillCentre f) 0 :=
  fill_harmonic hc hn (eventually_nhdsWithin_iff.mp he)

theorem slope_holomorphic {δ : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ δ z) :
    AnalyticAt ℂ (dslope δ z) z := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

theorem log_norm_unit {a : ℂ} {b : ℝ} (ha : a ≠ 0) :
    Real.log (Complex.normSq a / (2 * Real.exp b)) + b = 2 * Real.log ‖a‖ - Real.log 2 := by
  rw [Real.log_div (Complex.normSq_pos.mpr ha).ne' (by positivity),
    Complex.normSq_eq_norm_sq, Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_exp]
  push_cast
  ring

theorem log_cusp_unit {w a b c e : ℂ} {φ : ℝ}
    (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    Real.log (Complex.normSq a * (Complex.normSq (b / c) / (2 * Real.exp φ))) +
        (φ + Real.log (Complex.normSq e)) + 2 * Real.log ‖w‖ =
      2 * Real.log ‖a * b * e / (c / w)‖ - Real.log 2 := by
  rw [← mul_div_assoc, ← Complex.normSq_mul, ← add_assoc _ φ, log_norm_unit
    (mul_ne_zero ha (div_ne_zero hb hc)), Complex.normSq_eq_norm_sq, Real.log_pow,
    norm_mul, norm_div, norm_div, norm_mul, norm_mul, norm_div]
  have i := norm_ne_zero_iff.mpr ha
  have j := norm_ne_zero_iff.mpr hb
  have l := norm_ne_zero_iff.mpr hc
  have m := norm_ne_zero_iff.mpr he
  have r := norm_ne_zero_iff.mpr hw
  rw [Real.log_mul i (div_ne_zero j l), Real.log_div j l,
    Real.log_div (mul_ne_zero (mul_ne_zero i j) m) (div_ne_zero l r),
    Real.log_mul (mul_ne_zero i j) m, Real.log_mul i j, Real.log_div l r]
  push_cast
  ring

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
