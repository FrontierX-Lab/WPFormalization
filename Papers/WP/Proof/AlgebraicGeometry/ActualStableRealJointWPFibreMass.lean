import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRadialBound

/-! Absolute local mass of a corrected cusp density from both finite limits. -/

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


open Metric Physical.Liouville

theorem local_mass {r v f : ℂ → ℝ} {b k : ℝ} (hf : Measurable f)
    (he : ∀ z, f z = v z * r z)
    (hr : Tendsto (fun z => r z - 2 * Real.log (Real.log ‖z‖)) (𝓝[≠] (0 : ℂ)) (𝓝 b))
    (hv : Tendsto (fun z => radialScale z * v z) (𝓝[≠] (0 : ℂ)) (𝓝 k)) :
    ∃ ε > 0, IntegrableOn f (ball (0 : ℂ) ε) := by
  let B := ‖b‖ + 1
  let K := ‖k‖ + 1
  have h₁ := hr.norm.eventually (Iio_mem_nhds (show ‖b‖ < B from lt_add_one _))
  have h₂ := hv.norm.eventually (Iio_mem_nhds (show ‖k‖ < K from lt_add_one _))
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ‖f z‖ ≤ K * radialCap B z := by
    apply (eventually_nhdsWithin_iff (s := ({0} : Set ℂ)ᶜ)).mp
    filter_upwards [h₁, h₂, self_mem_nhdsWithin,
      (CuspCoordinate.shift_limit (0 : ℂ)).eventually (eventually_lt_atBot 0)]
      with z hz hz' hw hl
    rw [he]
    rw [sub_zero] at hl
    exact radial_bound hw hl (le_of_lt hz) (le_of_lt hz')
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp (hn.and
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) (Real.exp (-1))
      from ball_mem_nhds _ (Real.exp_pos _)))
  refine ⟨ε, hε, ?_⟩
  have hi := (radial_integrable B).mono_set (s := ball (0 : ℂ) ε) (fun _ hz => (h hz).2)
  apply (hi.const_mul K).mono' hf.aestronglyMeasurable
  have hn' : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := volume) (0 : ℂ))
  filter_upwards [ae_restrict_mem measurableSet_ball,
    (ae_restrict_of_ae hn')] with z hz hz'
  exact (h hz).1 hz'

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
