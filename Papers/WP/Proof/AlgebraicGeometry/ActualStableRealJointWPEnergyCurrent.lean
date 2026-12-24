import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPEnergyLimit

/-! No residual current along the nodal locus under the two energy estimates. -/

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

variable {hr} (M : Metrics hr)

theorem represents_of_energy
    (hf : ∀ i, ∀ p ∈ (charts hr).C.chart i, ∀ H : Height hr,
      (∃ U : Set V, IsOpen U ∧ p ∈ U ∧ IntegrableOn (fun x =>
        ‖fderiv ℝ (H.value i) x‖ ^ 2) (U ∩ smoothOpen hr i)) →
      ∃ U : Set V, IsOpen U ∧ p ∈ U ∧
        IntegrableOn (fun x => ‖M.curvature 0 i x‖) (U ∩ smoothOpen hr i) ∧
        IntegrableOn (fun x => ‖(M.connections.potential 0).form i x‖ ^ 2)
          (U ∩ smoothOpen hr i)) :
    RepresentsCurrent hr ((2 * Real.pi ^ 2) • StableReal.Joint.logarithmic hr)
      (fun i => extDeriv ((M.connections.potential 0).form i)) := by
  intro I _ a K hk hi
  obtain ⟨H, hH⟩ := finite_height_energy hr a K hk hi
  let U := M.connections.potential 0
  refine ⟨U.compactForm H, U.compact_class H,
    fun i S hS h => U.compact_agrees H i hS h, ?_⟩
  intro i k e τ hτ
  apply M.energy_limit H (a i) e (hk i) (hi i) _ τ hτ
  exact M.cost_from_local H (a i) (hk i) (hi i) (hH i)
    (fun p hp => hf _ p (hi i hp) H (hH i p hp))

end SmoothCurves.Metrics

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
