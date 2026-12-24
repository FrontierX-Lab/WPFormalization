import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTrinion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUnconditionalDilaton

/-! The geometric comparison left after the trinion, string and dilaton equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External MeasureTheory WP.V5.GenuineChildCut


def PositiveApproximation : Prop :=
  ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i),
    0 < WP.dimension g n → ChartApproximation hs (actualWPStableMeasure g n hs L hL) L

theorem PositiveApproximation.all (h : PositiveApproximation) : PhysicalApproximation := by
  intro g n L hs hL
  by_cases hd : 0 < WP.dimension g n
  · exact h g n L hs hL hd
  unfold WP.dimension at hd
  unfold WP.Stable at hs
  obtain rfl : g = 0 := by omega
  obtain rfl : n = 3 := by omega
  exact trinion_approximation L hL

theorem positive_iff : PositiveApproximation ↔ PhysicalApproximation :=
  ⟨PositiveApproximation.all,fun h g n L hs hL _ => h g n L hs hL⟩

theorem positive_volume (h : PositiveApproximation) (L : Fin n → ℝ)
    (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    (actualWPStableMeasure g n hs L hL Set.univ).toReal =
      ∑ d ∈ WP.degreeTuples g n, geometricBracket (physicalClasses h.all g n) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial) :=
  physical_volume h.all L hs hL


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
