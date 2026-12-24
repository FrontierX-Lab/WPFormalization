import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNModerate

/-! Actual boundary cutoffs need no independent exhaustion or compactness hypothesis. -/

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

def ModerateComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (F : BorderedWP.ClassicalFNCoordinates (actualWPPants g n hr) L)
    (J : Identification g C) (m : ℕ) (W : (domains hr).FiniteCover m)
    (N : SmoothCurves.Metrics hr),
    J.InCoordinates hr F W (fun i => N.curvature L (W.piece i).target) ∧
      ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen hr (W.piece i).target →
        N.Moderate L (W.piece i).target p

theorem log_of_moderate (L : Fin n → ℝ) (h : ModerateComparison hr L) :
    LogComparison hr L := by
  obtain ⟨F,J,m,W,N,hc,hm⟩ := h
  obtain ⟨T,hT,hD⟩ := Poincare.Test.exists_positive hr W
  exact ⟨F,J,m,W,N,Poincare.Test.height hr T hT,hc,fun i p hp hn =>
    N.log_of_moderate L T hT (W.piece i).target p ((W.piece i).inside hp)
      (hD i p hp) (hm i p hp hn)⟩

theorem positive_moderate (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → ModerateComparison hs L) :
    PositiveApproximation :=
  positive_log fun g n L hs hL hd => log_of_moderate hs L (h g n L hs hL hd)
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
