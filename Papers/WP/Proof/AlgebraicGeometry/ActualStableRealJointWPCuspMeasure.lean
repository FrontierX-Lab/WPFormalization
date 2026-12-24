import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTrinion

/-! Marked cusp comparison also identifies the physical zero-length measure. -/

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

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


open WPSource Holonomy.Goldman.Periods

theorem cusp_moderate {hr : 2 < 2 * g + n} (hc : CuffInput hr) :
    ModerateComparison hr 0 := by
  obtain ⟨σ, hσ, J, f, hf, ha, hb⟩ := hc
  let F := actualWPStableFN g n hr 0 (fun _ => le_rfl)
  obtain ⟨N, hN, hp, hw⟩ := ratio_potentials (sectionFN F hσ) ha hf
  let _ := actual_compact hr
  obtain ⟨m, ⟨W⟩⟩ := (domains hr).finite_cover (comparisons hr)
  exact ⟨sectionFN F hσ, J, m, W, N.metrics,
    J.coordinates_of_potentials hr (sectionFN F hσ) N hN hp W,
    fun i p h₁ h₂ => moderate_reading hp hw (hb _ p ((W.piece i).inside h₁) h₂)⟩

theorem cusp_classes_measure (h : 0 < WP.dimension g n → CuffInput hr) :
    HasCuffClass hr (cohomologyData g n) ∧
      ChartApproximation hr (actualWPStableMeasure g n hr 0 (fun _ => le_rfl)) 0 := by
  by_cases hd : 0 < WP.dimension g n
  · exact ⟨cohomologyData_cuff hr (h hd), chart_metric hr 0 _
      (metric_of_log hr 0 (log_of_moderate hr 0 (cusp_moderate (h hd))))⟩
  unfold WP.dimension at hd
  obtain rfl : g = 0 := by omega
  obtain rfl : n = 3 := by omega
  exact ⟨trinion_wp, trinion_approximation 0 _⟩

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
