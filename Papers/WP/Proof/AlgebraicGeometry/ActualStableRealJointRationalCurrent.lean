import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundedCuff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRealization

/-! The geometric rational WP class and Wolpert normalization from bounded local data. -/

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

theorem genusZero_bounded {n : ℕ} (hr : 2 < 2 * 0 + n)
    {σ : PositiveInternalCuffLengths 0 n → MarkedClass (actualWPPeripheral 0 n hr) 0}
    (hσ : WaistSection (actualWPPants 0 n hr) σ)
    (f : Index (families hr) → RealModel (WP.dimension 0 n) → ℝ)
    (hf : InvariantDifference hr 0 f)
    (ha : MarkedAtlas hr f
      (sectionFN (actualWPStableFN 0 n hr 0 (fun _ => le_rfl)) hσ))
    (hb : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖f i x‖ ≤ B) :
    let D := cohomologyData 0 n
    HasCuffClass hr D ∧ D.wpClass = (2 * Real.pi ^ 2) • D.kappa₁ := by
  refine ⟨?_, (cohomologyData 0 n).wolpert⟩
  exact bounded_cuff_class hr hσ (Surface.genusZero_identification hr ha.uniformizes)
    f hf (ha.genusZero_ratio (Surface.genusZero_algebraizes hr)) hb

end Holonomy.Goldman.Periods

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
