import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNApproximation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPositiveApproximation

/-! Local analytic inputs on the positive-dimensional slices of the fixed physical family. -/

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

open WP.V5.Local.WPSource

/-- Only local lifts, Jacobians, and pointwise analytic bounds enter the comparison. -/
def LocalComparison (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) : Prop :=
  let P := actualWPPeripheral g n hr
  let F := actualWPStableFN g n hr L hL
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (O : BorderedWP.OrbifoldMeasureCharts P F M C (actualWPStableMeasure g n hr L hL))
    (m : ℕ) (W : (domains hr).FiniteCover m)
    (π : Fin m → V → BorderedWP.Moduli P L) (δ : Fin m → V → ℝ) (η : ℕ → Primitive hr),
    (∀ i, Measurable (π i)) ∧ (∀ i, Measurable (δ i)) ∧ Registered hr F O W π δ ∧
    (∀ i, ∀ᵐ z : V, (W.piece i).realWeight z ≠ 0 →
      Tendsto (fun j => localDensity hr W (regular hr L (η j)) i z) atTop (𝓝 (δ i z))) ∧
    (∀ i, ∃ b : V → ℝ, Integrable b ∧
      ∀ j, ∀ᵐ z : V, ‖weightedDensity hr W (regular hr L (η j)) i z‖ ≤ b z)

theorem positive
    (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i),
      0 < WP.dimension g n → LocalComparison hs L hL) : PositiveApproximation := by
  intro g n L hs hL hd
  obtain ⟨O,m,W,π,δ,η,hπ,hδ,hR,hl,hb⟩ := h g n L hs hL hd
  exact chart hs (actualWPStableFN g n hs L hL) O W hπ hδ hR η hl hb

theorem physical
    (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i),
      0 < WP.dimension g n → LocalComparison hs L hL) : PhysicalApproximation :=
  (positive h).all

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
