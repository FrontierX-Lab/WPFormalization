import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPEnergyCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPScalarEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPClassField

/-! Bounded local weights suffice for the actual compact WP class, without derivative bounds. -/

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

namespace Holonomy.Goldman.Periods
open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP
open WPSource Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr
local notation "C₀" => actualBorderedInversePrecompositionAction P₀ (0 : Fin n → ℝ)
  (actualGeometricMarkingGroup P₀)

theorem bounded_cuff_class
    {σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0}
    (hσ : WaistSection (actualWPPants g n hr) σ)
    (J : Identification g C₀) (f : Idx → V → ℝ)
    (hf : InvariantDifference hr 0 f)
    (ha : RatioAtlas hr
      (sectionFN (actualWPStableFN g n hr 0 (fun _ => le_rfl)) hσ) J f)
    (hb : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖f i x‖ ≤ B) :
    HasCuffClass hr (cohomologyData g n) := by
  rw [cohomologyData_stable hr]
  apply stableData_cuff_class
  let F := actualWPStableFN g n hr 0 (fun _ => le_rfl)
  obtain ⟨N, _, hp, hw⟩ := ratio_potentials (sectionFN F hσ) ha hf
  let U := N.metrics.connections.potential 0
  refine ⟨σ, hσ, J, fun i => extDeriv (U.form i), ?_, N.metrics.represents_of_energy ?_⟩
  · exact represents_cuffs _ ha hw
  intro i p hy H he
  apply Boundary.scalar_energy N H i hy (hp i) _ he
  by_cases hs : p ∈ smoothOpen hr i
  · have hc := (N.smooth i p hs).continuousAt
    refine ⟨‖N.value i p‖ + 1, ?_⟩
    filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx _
    exact hx.le
  obtain ⟨B, hB⟩ := hb i p hy hs
  refine ⟨B, ?_⟩
  filter_upwards [hB] with x hx hu
  rw [hw i x hu]
  exact hx hu

end Holonomy.Goldman.Periods

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
