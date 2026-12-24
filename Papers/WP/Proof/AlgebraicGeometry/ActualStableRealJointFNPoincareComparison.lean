import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPoincarePatch

/-! Normal-crossing estimates on actual Hermitian forms imply the chart approximation. -/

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


namespace SmoothCurves.Metrics

variable {hr} (M : Metrics hr) (L : Fin n → ℝ) (H : Height hr)

/-- At a nodal curve use local disk coordinates, with the log scale in the punctured slots. -/
def LogBounds (i : Idx) (p : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ ∃ (P : Poincare.Patch (U ∩ smoothOpen hr i))
    (B : ℝ), 0 ≤ B ∧ ∀ x ∈ U ∩ smoothOpen hr i,
      ‖(P.deriv x).symm.toContinuousLinearMap‖ ≤ B ∧
      ‖(M.curvature L i x).compContinuousLinearMap (P.frame x)‖ ≤ B ∧
      ‖(fderiv ℝ (H.value i) x).comp (P.frame x)‖ ≤ B ∧
      ‖((M.connections.potential L).form i x).compContinuousLinearMap (P.frame x)‖ ≤ B

theorem cusp_of_logBounds (i : Idx) (p : V) (h : M.LogBounds L H i p) :
    M.Cusp L H i p := by
  obtain ⟨U,ho,hp,P,B,hB,h⟩ := h
  let c := 3 * ‖(complexify d₀).toContinuousLinearMap‖
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : B ≤ B + B * c := le_add_of_nonneg_right (by positivity)
  refine ⟨U,ho,hp,P.auxiliary,P.injective,P.bounded,P.differentiableOn,B+B*c,by positivity,?_⟩
  intro x hx
  obtain ⟨hd,h₁,h₂,h₃⟩ := h x hx
  exact ⟨P.frame x,P.det hx,(P.bound_frame hx).trans
    ((mul_le_mul_of_nonneg_right hd hc).trans (le_add_of_nonneg_left hB)),
    h₁.trans hb,h₂.trans hb,h₃.trans hb⟩

end SmoothCurves.Metrics

open WP.V5.Local.WPSource

def LogComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (F : BorderedWP.ClassicalFNCoordinates (actualWPPants g n hr) L)
    (J : Identification g C) (m : ℕ) (W : (domains hr).FiniteCover m)
    (N : SmoothCurves.Metrics hr) (H : Height hr),
    J.InCoordinates hr F W (fun i => N.curvature L (W.piece i).target) ∧
      ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen hr (W.piece i).target →
        N.LogBounds L H (W.piece i).target p

theorem metric_of_log (L : Fin n → ℝ) (h : LogComparison hr L) :
    MetricComparison hr L := by
  obtain ⟨F,J,m,W,N,H,hc,hl⟩ := h
  exact ⟨F,J,m,W,N,H,hc,fun i p hp hn => N.cusp_of_logBounds L H _ p (hl i p hp hn)⟩

theorem positive_log (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → LogComparison hs L) :
    PositiveApproximation :=
  positive_metric fun g n L hs hL hd => metric_of_log hs L (h g n L hs hL hd)
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
